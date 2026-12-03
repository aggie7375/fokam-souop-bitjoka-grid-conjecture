import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Resolution of the Fokam Souop–Bitjoka Grid Conjecture (Problem 6)

We prove that for every integer `r ≥ 3`, the minimum order `η(P_r □ P_r)` of a finite
abelian group admitting a Cayley graph that contains the `r × r` grid graph `P_r □ P_r`
as an induced subgraph is exactly `r * (r + 2)`.

Reference: Rigobert Fokam Souop and Laurent Bitjoka,
"Minimum abelian Cayley hosts: complete multipartite graphs, double stars,
and a lower bound for the tree problem of Babai and Sós",
arXiv:2611.38607v1 (28 Nov 2026), Section 9, Problem 6.
-/

namespace GridConjecture

open Finset

/-! ## Section 1: Exact Problem Definitions -/

/-- Two vertices `(i, j)` and `(k, l)` of the `r × r` grid `P_r □ P_r` are adjacent
iff `|i - k| + |j - l| = 1`, defined using exact integer absolute values (no truncated
natural-number subtraction). -/
def GridAdj (r : ℕ) (u v : Fin r × Fin r) : Prop :=
  Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) + Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) = 1

instance (r : ℕ) : DecidableRel (GridAdj r) := fun u v =>
  inferInstanceAs (Decidable
    (Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) + Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) = 1))

lemma gridAdj_iff {r : ℕ} {u v : Fin r × Fin r} :
    GridAdj r u v ↔
      (u.1 = v.1 ∧ (v.2.val = u.2.val + 1 ∨ u.2.val = v.2.val + 1)) ∨
      (u.2 = v.2 ∧ (v.1.val = u.1.val + 1 ∨ u.1.val = v.1.val + 1)) := by
  unfold GridAdj
  rw [Fin.ext_iff, Fin.ext_iff]
  have h1 : ∀ a b : ℕ, Int.natAbs ((a : ℤ) - (b : ℤ)) = 0 ↔ a = b := by
    intro a b; omega
  have h2 : ∀ a b : ℕ, Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 ↔ b = a + 1 ∨ a = b + 1 := by
    intro a b
    constructor
    · intro h
      have hz : ((a : ℤ) - (b : ℤ)) = 1 ∨ ((a : ℤ) - (b : ℤ)) = -1 := by
        have := Int.natAbs_eq ((a : ℤ) - (b : ℤ))
        omega
      omega
    · rintro (rfl | rfl) <;> simp
  constructor
  · intro h
    have hcases : (Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) = 0 ∧
        Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) = 1) ∨
        (Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) = 0 ∧
        Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) = 1) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨(h1 _ _).mp ha, (h2 _ _).mp hb⟩
    · exact Or.inr ⟨(h1 _ _).mp ha, (h2 _ _).mp hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [(h1 _ _).mpr ha, (h2 _ _).mpr hb]
    · rw [(h1 _ _).mpr ha, (h2 _ _).mpr hb]

lemma gridAdj_symm {r : ℕ} {u v : Fin r × Fin r} (h : GridAdj r u v) : GridAdj r v u := by
  rw [gridAdj_iff] at h ⊢
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma gridAdj_irrefl {r : ℕ} (u : Fin r × Fin r) : ¬ GridAdj r u u := by
  rw [gridAdj_iff]; omega

/-- A connection set `S` in an abelian group `Γ` excludes `0` and is closed under negation. -/
def IsConnectionSet {Γ : Type*} [AddCommGroup Γ] (S : Finset Γ) : Prop :=
  (0 : Γ) ∉ S ∧ ∀ s ∈ S, -s ∈ S

/-- An induced embedding of `P_r □ P_r` into `Cay(Γ, S)`.
Since `0 ∉ S` and `¬GridAdj r u u`, the biconditional over all pairs `(u, v)` is equivalent
to the biconditional over all distinct pairs `u ≠ v`. -/
def IsInducedCayleyEmbedding {Γ : Type*} [AddCommGroup Γ]
    (r : ℕ) (S : Finset Γ) (f : Fin r × Fin r → Γ) : Prop :=
  IsConnectionSet S ∧ Function.Injective f ∧
    ∀ u v : Fin r × Fin r, GridAdj r u v ↔ f v - f u ∈ S

/-- `HasAbelianCayleyHost r N` holds iff there exists a finite abelian group `Γ` of
cardinality `N`, a connection set `S ⊆ Γ \ {0}` with `S = -S`, and an induced embedding
of `P_r □ P_r` into `Cay(Γ, S)`. -/
def HasAbelianCayleyHost (r N : ℕ) : Prop :=
  ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Fintype Γ),
    Fintype.card Γ = N ∧
    ∃ (S : Finset Γ) (f : Fin r × Fin r → Γ), IsInducedCayleyEmbedding r S f

/-- Translation of an induced embedding preserves the induced embedding property. -/
lemma isInducedCayleyEmbedding_translate {Γ : Type*} [AddCommGroup Γ]
    {r : ℕ} {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) (c : Γ) :
    IsInducedCayleyEmbedding r S (fun u => f u - c) := by
  refine ⟨hf.1, ?_, ?_⟩
  · intro u v h
    exact hf.2.1 (sub_left_inj.mp h)
  · intro u v
    have : (f v - c) - (f u - c) = f v - f u := by abel
    rw [this]
    exact hf.2.2 u v

/-- Transporting an induced embedding along an additive group equivalence. -/
lemma isInducedCayleyEmbedding_equiv {Γ Γ' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
    {r : ℕ} {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) (e : Γ ≃+ Γ') :
    IsInducedCayleyEmbedding r (S.map e.toEquiv.toEmbedding) (e ∘ f) := by
  refine ⟨⟨?_, ?_⟩, e.injective.comp hf.2.1, ?_⟩
  · intro h0
    rw [mem_map] at h0
    obtain ⟨s, hs, hse⟩ := h0
    have : s = 0 := e.injective (by simpa using hse)
    exact hf.1.1 (this ▸ hs)
  · intro s' hs'
    rw [mem_map] at hs' ⊢
    obtain ⟨s, hs, rfl⟩ := hs'
    exact ⟨-s, hf.1.2 s hs, map_neg e s⟩
  · intro u v
    rw [hf.2.2 u v, mem_map]
    constructor
    · intro h
      exact ⟨f v - f u, h, map_sub e (f v) (f u)⟩
    · rintro ⟨s, hs, hse⟩
      have : f v - f u = s := e.injective (by simpa [map_sub] using hse.symm)
      rw [this]
      exact hs

/-! ## Section 2: Upper Bound (Proposition 4.4, Twisted Grid) -/

/-- Explicit twisted-grid embedding of `P_r □ P_r` into `Cay(ZMod (r*(r+2)), {±1, ±(r+1)})`. -/
theorem prop_4_4_upper_bound (r : ℕ) (hr : 3 ≤ r) :
    HasAbelianCayleyHost r (r * (r + 2)) := by
  set N : ℕ := r * (r + 2) with hN_def
  have hN_pos : 0 < N := by nlinarith
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  let S : Finset (ZMod N) :=
    {(1 : ZMod N), -(1 : ZMod N), ((r + 1 : ℕ) : ZMod N), -((r + 1 : ℕ) : ZMod N)}
  let f : Fin r × Fin r → ZMod N := fun u => ((u.1.val + (r + 1) * u.2.val : ℕ) : ZMod N)
  refine ⟨ZMod N, inferInstance, inferInstance, ZMod.card N, S, f, ?_⟩
  have h_natCast_ne_zero : ∀ k : ℕ, 0 < k → k < N → (k : ZMod N) ≠ 0 := by
    intro k hk0 hklt h0
    have hdvd : N ∣ k := (ZMod.natCast_eq_zero_iff k N).mp h0
    have hle : N ≤ k := Nat.le_of_dvd hk0 hdvd
    omega
  have h_zero_not_mem : (0 : ZMod N) ∉ S := by
    simp only [S, mem_insert, mem_singleton, not_or]
    have h1 : ((1 : ℕ) : ZMod N) ≠ 0 := h_natCast_ne_zero 1 (by omega) (by nlinarith)
    have hr1 : ((r + 1 : ℕ) : ZMod N) ≠ 0 := h_natCast_ne_zero (r + 1) (by omega) (by nlinarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact h1 (by simpa using h.symm)
    · intro h; exact h1 (by simpa using congrArg Neg.neg h.symm)
    · intro h; exact hr1 h.symm
    · intro h; exact hr1 (by simpa using congrArg Neg.neg h.symm)
  have h_symm : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    simp only [S, mem_insert, mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  have h_diff_eq : ∀ u v : Fin r × Fin r,
      f v - f u = (((v.1.val : ℤ) - (u.1.val : ℤ) + ((r : ℤ) + 1) * ((v.2.val : ℤ) - (u.2.val : ℤ)) : ℤ) : ZMod N) := by
    intro u v
    simp only [f]
    push_cast
    ring
  have h_inj : Function.Injective f := by
    intro u v huv
    have hlt_u : u.1.val + (r + 1) * u.2.val < N := by
      have hu1 := u.1.isLt; have hu2 := u.2.isLt; nlinarith
    have hlt_v : v.1.val + (r + 1) * v.2.val < N := by
      have hv1 := v.1.isLt; have hv2 := v.2.isLt; nlinarith
    have heq_nat : u.1.val + (r + 1) * u.2.val = v.1.val + (r + 1) * v.2.val := by
      have h1 := congrArg ZMod.val huv
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_u, Nat.mod_eq_of_lt hlt_v] at h1
      exact h1
    have hu1 := u.1.isLt; have hv1 := v.1.isLt
    have h2 : u.2.val = v.2.val := by nlinarith
    have h1 : u.1.val = v.1.val := by nlinarith
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  refine ⟨⟨h_zero_not_mem, h_symm⟩, h_inj, ?_⟩
  intro u v
  rw [h_diff_eq u v]
  set di : ℤ := (v.1.val : ℤ) - (u.1.val : ℤ)
  set dj : ℤ := (v.2.val : ℤ) - (u.2.val : ℤ)
  set d : ℤ := di + ((r : ℤ) + 1) * dj
  have hdi_b : -(r : ℤ) + 1 ≤ di ∧ di ≤ (r : ℤ) - 1 := by
    have := u.1.isLt; have := v.1.isLt; omega
  have hdj_b : -(r : ℤ) + 1 ≤ dj ∧ dj ≤ (r : ℤ) - 1 := by
    have := u.2.isLt; have := v.2.isLt; omega
  have hd_b : -((r : ℤ) * r + r - 2) ≤ d ∧ d ≤ (r : ℤ) * r + r - 2 := by
    constructor <;> nlinarith
  have hN_z : (N : ℤ) = (r : ℤ) * r + 2 * (r : ℤ) := by
    rw [hN_def]; push_cast; ring
  constructor
  · intro hadj
    rw [gridAdj_iff] at hadj
    simp only [S, mem_insert, mem_singleton]
    have hcases : (di = 1 ∧ dj = 0) ∨ (di = -1 ∧ dj = 0) ∨ (di = 0 ∧ dj = 1) ∨ (di = 0 ∧ dj = -1) := by
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have := congrArg Fin.val h1; omega
      · have := congrArg Fin.val h1; omega
      · have := congrArg Fin.val h1; omega
      · have := congrArg Fin.val h1; omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; have : d = 1 := by simp only [d, h1, h2]; ring
      rw [this]; simp
    · right; left; have : d = -1 := by simp only [d, h1, h2]; ring
      rw [this]; simp
    · right; right; left; have : d = (r : ℤ) + 1 := by simp only [d, h1, h2]; ring
      rw [this]; push_cast; rfl
    · right; right; right; have : d = -((r : ℤ) + 1) := by simp only [d, h1, h2]; ring
      rw [this]; push_cast; ring
  · intro hmem
    simp only [S, mem_insert, mem_singleton] at hmem
    have h_int_eq : ∀ c : ℤ, -((r : ℤ) + 1) ≤ c → c ≤ (r : ℤ) + 1 →
        (d : ZMod N) = (c : ZMod N) → d = c := by
      intro c hc1 hc2 hmod
      have h0 : ((d - c : ℤ) : ZMod N) = 0 := by push_cast; exact sub_eq_zero.mpr hmod
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨k, hk⟩ := h0
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : 1 ≤ k ∨ k ≤ -1 := by omega
        rcases h1 with hpos | hneg <;> nlinarith
      rw [hk0, mul_zero] at hk
      omega
    have hd_val : d = 1 ∨ d = -1 ∨ d = (r : ℤ) + 1 ∨ d = -((r : ℤ) + 1) := by
      rcases hmem with h | h | h | h
      · left; exact h_int_eq 1 (by omega) (by omega) (by simpa using h)
      · right; left; exact h_int_eq (-1) (by omega) (by omega) (by simpa using h)
      · right; right; left
        exact h_int_eq ((r : ℤ) + 1) (by omega) (by omega) (by push_cast; simpa using h)
      · right; right; right
        exact h_int_eq (-((r : ℤ) + 1)) (by omega) (by omega) (by push_cast; simpa using h)
    rw [gridAdj_iff]
    rcases hd_val with h | h | h | h
    · have hdj0 : dj = 0 := by nlinarith
      have hdi1 : di = 1 := by nlinarith
      exact Or.inr ⟨Fin.ext (by omega), Or.inl (by omega)⟩
    · have hdj0 : dj = 0 := by nlinarith
      have hdi1 : di = -1 := by nlinarith
      exact Or.inr ⟨Fin.ext (by omega), Or.inr (by omega)⟩
    · have hdj1 : dj = 1 := by nlinarith
      have hdi0 : di = 0 := by nlinarith
      exact Or.inl ⟨Fin.ext (by omega), Or.inl (by omega)⟩
    · have hdj1 : dj = -1 := by nlinarith
      have hdi0 : di = 0 := by nlinarith
      exact Or.inl ⟨Fin.ext (by omega), Or.inr (by omega)⟩

/-! ## Section 3: Connected Reduction and Erdős–Kelly Degree Restrictions -/

/-- Connected reduction (Lemma 2.3): any induced embedding of `P_r □ P_r` (`r ≥ 1`) into
`Cay(Γ, S)` restricts to an induced embedding into `Cay(⟨S⟩, S)` with `|⟨S⟩| ≤ |Γ|`. -/
lemma connected_reduction {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 1 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) :
    ∃ (K : AddSubgroup Γ) (_ : Fintype K) (S' : Finset K) (f' : Fin r × Fin r → K),
      Fintype.card K ≤ Fintype.card Γ ∧
      S'.card = S.card ∧
      AddSubgroup.closure (S' : Set K) = ⊤ ∧
      IsInducedCayleyEmbedding r S' f' := by
  classical
  let K : AddSubgroup Γ := AddSubgroup.closure (S : Set Γ)
  let g : Fin r × Fin r → Γ := fun u => f u - f (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hg : IsInducedCayleyEmbedding r S g := isInducedCayleyEmbedding_translate hf _
  have hg0 : g (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 := sub_self _
  have hg_mem : ∀ u : Fin r × Fin r, g u ∈ K := by
    intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    induction i with
    | zero =>
      induction j with
      | zero =>
        rw [hg0]; exact K.zero_mem
      | succ j ih =>
        have hstep : GridAdj r (⟨0, hi⟩, ⟨j, by omega⟩) (⟨0, hi⟩, ⟨j + 1, hj⟩) := by
          rw [gridAdj_iff]; exact Or.inl ⟨rfl, Or.inl rfl⟩
        have hdiff : g (⟨0, hi⟩, ⟨j + 1, hj⟩) - g (⟨0, hi⟩, ⟨j, by omega⟩) ∈ S :=
          (hg.2.2 _ _).mp hstep
        have hsum : g (⟨0, hi⟩, ⟨j + 1, hj⟩) =
            (g (⟨0, hi⟩, ⟨j + 1, hj⟩) - g (⟨0, hi⟩, ⟨j, by omega⟩)) + g (⟨0, hi⟩, ⟨j, by omega⟩) := by
          abel
        rw [hsum]
        exact K.add_mem (AddSubgroup.subset_closure hdiff) (ih (by omega))
    | succ i ih =>
      have hstep : GridAdj r (⟨i, by omega⟩, ⟨j, hj⟩) (⟨i + 1, hi⟩, ⟨j, hj⟩) := by
        rw [gridAdj_iff]; exact Or.inr ⟨rfl, Or.inl rfl⟩
      have hdiff : g (⟨i + 1, hi⟩, ⟨j, hj⟩) - g (⟨i, by omega⟩, ⟨j, hj⟩) ∈ S :=
        (hg.2.2 _ _).mp hstep
      have hsum : g (⟨i + 1, hi⟩, ⟨j, hj⟩) =
          (g (⟨i + 1, hi⟩, ⟨j, hj⟩) - g (⟨i, by omega⟩, ⟨j, hj⟩)) + g (⟨i, by omega⟩, ⟨j, hj⟩) := by
        abel
      rw [hsum]
      exact K.add_mem (AddSubgroup.subset_closure hdiff) (ih (by omega))
  let emb : {s // s ∈ S} ↪ K :=
    ⟨fun s => ⟨s.1, AddSubgroup.subset_closure s.2⟩, by
      intro a b h
      exact Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let S' : Finset K := S.attach.map emb
  let f' : Fin r × Fin r → K := fun u => ⟨g u, hg_mem u⟩
  refine ⟨K, inferInstance, S', f', Fintype.card_subtype_le _, ?_, ?_, ?_⟩
  · simp [S']
  · rw [eq_top_iff]
    intro x _
    have hmap : ∀ y (hy : y ∈ K), (⟨y, hy⟩ : K) ∈ AddSubgroup.closure (S' : Set K) := by
      intro y hy
      refine AddSubgroup.closure_induction
        (p := fun y hy => (⟨y, hy⟩ : K) ∈ AddSubgroup.closure (S' : Set K))
        ?_ ?_ ?_ ?_ hy
      · intro s hs
        apply AddSubgroup.subset_closure
        simp only [S', emb, mem_coe, mem_map, mem_attach, true_and]
        exact ⟨⟨s, hs⟩, rfl⟩
      · exact AddSubgroup.zero_mem _
      · intro a b ha hb iha ihb
        exact AddSubgroup.add_mem _ iha ihb
      · intro a ha iha
        exact AddSubgroup.neg_mem _ iha
    exact hmap x.1 x.2
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro h0
      simp only [S', emb, mem_map, mem_attach, true_and] at h0
      obtain ⟨⟨s, hs⟩, hse⟩ := h0
      have : s = 0 := congrArg Subtype.val hse
      exact hg.1.1 (this ▸ hs)
    · intro s hs
      simp only [S', emb, mem_map, mem_attach, true_and] at hs ⊢
      obtain ⟨⟨a, ha⟩, rfl⟩ := hs
      exact ⟨⟨-a, hg.1.2 a ha⟩, rfl⟩
    · intro u v h
      exact hg.2.1 (congrArg Subtype.val h)
    · intro u v
      rw [hg.2.2 u v]
      simp only [S', emb, f', mem_map, mem_attach, true_and]
      constructor
      · intro h
        exact ⟨⟨g v - g u, h⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, hval⟩
        have : a = g v - g u := congrArg Subtype.val hval
        exact this ▸ ha

/-- Every vertex `(1, 1)` of `P_r □ P_r` (`r ≥ 3`) has 4 distinct neighbors, so `|S| ≥ 4`. -/
lemma card_S_ge_four {Γ : Type*} [AddCommGroup Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) :
    4 ≤ S.card := by
  classical
  let c : Fin r × Fin r := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let n1 : Fin r × Fin r := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let n2 : Fin r × Fin r := (⟨2, by omega⟩, ⟨1, by omega⟩)
  let n3 : Fin r × Fin r := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let n4 : Fin r × Fin r := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let nb : Finset (Fin r × Fin r) := {n1, n2, n3, n4}
  have hnb_card : nb.card = 4 := by
    have h12 : n1 ≠ n2 := by intro h; simp [n1, n2, Prod.ext_iff, Fin.ext_iff] at h
    have h13 : n1 ≠ n3 := by intro h; simp [n1, n3, Prod.ext_iff, Fin.ext_iff] at h
    have h14 : n1 ≠ n4 := by intro h; simp [n1, n4, Prod.ext_iff, Fin.ext_iff] at h
    have h23 : n2 ≠ n3 := by intro h; simp [n2, n3, Prod.ext_iff, Fin.ext_iff] at h
    have h24 : n2 ≠ n4 := by intro h; simp [n2, n4, Prod.ext_iff, Fin.ext_iff] at h
    have h34 : n3 ≠ n4 := by intro h; simp [n3, n4, Prod.ext_iff, Fin.ext_iff] at h
    simp [nb, h12, h13, h14, h23, h24, h34]
  have hsub : nb.image (fun v => f v - f c) ⊆ S := by
    intro s hs
    rw [mem_image] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    rw [← hf.2.2 c v]
    simp only [nb, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (rw [gridAdj_iff]; simp [c, n1, n2, n3, n4])
  have hinj : Set.InjOn (fun v => f v - f c) (nb : Set (Fin r × Fin r)) := by
    intro u _ v _ h
    exact hf.2.1 (sub_left_inj.mp h)
  calc 4 = nb.card := hnb_card.symm
    _ = (nb.image (fun v => f v - f c)).card := (card_image_of_injOn hinj).symm
    _ ≤ S.card := card_le_card hsub

/-- Since `P_r □ P_r` (`r ≥ 3`) is not regular (corner `(0,0)` has degree 2, center `(1,1)`
has degree 4), any Cayley host satisfies `r^2 < |Γ|`. -/
lemma card_host_gt_sq {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) :
    r * r < Fintype.card Γ := by
  classical
  have hle : r * r ≤ Fintype.card Γ := by
    have := Fintype.card_le_of_injective f hf.2.1
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf.2.1, by simpa [Fintype.card_prod, Fintype.card_fin] using heq⟩
    have hS4 : 4 ≤ S.card := card_S_ge_four hr hf
    let o : Fin r × Fin r := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let nb0 : Finset (Fin r × Fin r) := Finset.univ.filter (fun v => GridAdj r o v)
    have hnb0_le : nb0.card ≤ 2 := by
      let p1 : Fin r × Fin r := (⟨1, by omega⟩, ⟨0, by omega⟩)
      let p2 : Fin r × Fin r := (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hsub : nb0 ⊆ {p1, p2} := by
        intro v hv
        simp only [nb0, mem_filter, mem_univ, true_and, gridAdj_iff, o] at hv
        simp only [p1, p2, mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff]
        rcases hv with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
          · have h1' := congrArg Fin.val h1; dsimp at h1' h2; omega
      exact (card_le_card hsub).trans card_le_two
    have hS_le : S.card ≤ nb0.card := by
      have hsub : S ⊆ nb0.image (fun v => f v - f o) := by
        intro s hs
        obtain ⟨v, hv⟩ := hbij.2 (f o + s)
        rw [mem_image]
        refine ⟨v, ?_, by rw [hv]; abel⟩
        simp only [nb0, mem_filter, mem_univ, true_and]
        rw [hf.2.2 o v, hv]
        simpa using hs
      exact (card_le_card hsub).trans card_image_le
    omega

/-- The number of directed edges of `P_r □ P_r` is `4 * r * (r - 1)`. -/
lemma card_grid_directed_edges (r : ℕ) (hr : 1 ≤ r) :
    (Finset.univ.filter (fun p : (Fin r × Fin r) × (Fin r × Fin r) => GridAdj r p.1 p.2)).card =
      4 * r * (r - 1) := by
  classical
  let E_all := Finset.univ.filter (fun p : (Fin r × Fin r) × (Fin r × Fin r) => GridAdj r p.1 p.2)
  let E_h1 := Finset.univ.filter (fun p : (Fin r × Fin r) × (Fin r × Fin r) => p.1.1 = p.2.1 ∧ p.2.2.val = p.1.2.val + 1)
  let E_h2 := Finset.univ.filter (fun p : (Fin r × Fin r) × (Fin r × Fin r) => p.1.1 = p.2.1 ∧ p.1.2.val = p.2.2.val + 1)
  let E_v1 := Finset.univ.filter (fun p : (Fin r × Fin r) × (Fin r × Fin r) => p.1.2 = p.2.2 ∧ p.2.1.val = p.1.1.val + 1)
  let E_v2 := Finset.univ.filter (fun p : (Fin r × Fin r) × (Fin r × Fin r) => p.1.2 = p.2.2 ∧ p.1.1.val = p.2.1.val + 1)
  have hpart : E_all = E_h1 ∪ E_h2 ∪ E_v1 ∪ E_v2 := by
    ext ⟨u, v⟩
    simp only [E_all, E_h1, E_h2, E_v1, E_v2, mem_union, mem_filter, mem_univ, true_and, gridAdj_iff]
    tauto
  have hd12 : Disjoint E_h1 E_h2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E_h1, E_h2, mem_filter, mem_univ, true_and] at hp1 hp2; omega
  have hd12_v1 : Disjoint (E_h1 ∪ E_h2) E_v1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E_h1, E_h2, E_v1, mem_union, mem_filter, mem_univ, true_and, Fin.ext_iff] at hp1 hp2; omega
  have hd12v1_v2 : Disjoint (E_h1 ∪ E_h2 ∪ E_v1) E_v2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E_h1, E_h2, E_v1, E_v2, mem_union, mem_filter, mem_univ, true_and, Fin.ext_iff] at hp1 hp2; omega
  have hcard_base : ∀ (A : Finset ((Fin r × Fin r) × (Fin r × Fin r))),
      (∃ e : Fin r × Fin (r - 1) ≃ {p // p ∈ A}, True) → A.card = r * (r - 1) := by
    intro A ⟨e, _⟩
    have := Fintype.card_congr e
    simpa [Fintype.card_prod, Fintype.card_fin] using this.symm
  have hc_h1 : E_h1.card = r * (r - 1) := by
    apply hcard_base
    refine ⟨⟨fun ⟨i, j⟩ => ⟨((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩)), by simp [E_h1]⟩,
      fun ⟨p, hp⟩ => ⟨p.1.1, ⟨p.1.2.val, by
        simp only [E_h1, mem_filter, mem_univ, true_and] at hp
        have := p.2.2.isLt; omega⟩⟩,
      by intro ⟨i, j⟩; simp,
      by intro ⟨⟨u, v⟩, hp⟩
         simp only [E_h1, mem_filter, mem_univ, true_and] at hp
         apply Subtype.ext; apply Prod.ext <;> apply Prod.ext <;> simp [Fin.ext_iff, hp.1, hp.2]⟩, trivial⟩
  have hc_h2 : E_h2.card = r * (r - 1) := by
    apply hcard_base
    refine ⟨⟨fun ⟨i, j⟩ => ⟨((i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val, by omega⟩)), by simp [E_h2]⟩,
      fun ⟨p, hp⟩ => ⟨p.1.1, ⟨p.2.2.val, by
        simp only [E_h2, mem_filter, mem_univ, true_and] at hp
        have := p.1.2.isLt; omega⟩⟩,
      by intro ⟨i, j⟩; simp,
      by intro ⟨⟨u, v⟩, hp⟩
         simp only [E_h2, mem_filter, mem_univ, true_and] at hp
         apply Subtype.ext; apply Prod.ext <;> apply Prod.ext <;> simp [Fin.ext_iff, hp.1, hp.2]⟩, trivial⟩
  have hc_v1 : E_v1.card = r * (r - 1) := by
    apply hcard_base
    refine ⟨⟨fun ⟨j, i⟩ => ⟨((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j)), by simp [E_v1]⟩,
      fun ⟨p, hp⟩ => ⟨p.1.2, ⟨p.1.1.val, by
        simp only [E_v1, mem_filter, mem_univ, true_and] at hp
        have := p.2.1.isLt; omega⟩⟩,
      by intro ⟨j, i⟩; simp,
      by intro ⟨⟨u, v⟩, hp⟩
         simp only [E_v1, mem_filter, mem_univ, true_and] at hp
         apply Subtype.ext; apply Prod.ext <;> apply Prod.ext <;> simp [Fin.ext_iff, hp.1, hp.2]⟩, trivial⟩
  have hc_v2 : E_v2.card = r * (r - 1) := by
    apply hcard_base
    refine ⟨⟨fun ⟨j, i⟩ => ⟨((⟨i.val + 1, by omega⟩, j), (⟨i.val, by omega⟩, j)), by simp [E_v2]⟩,
      fun ⟨p, hp⟩ => ⟨p.1.2, ⟨p.2.1.val, by
        simp only [E_v2, mem_filter, mem_univ, true_and] at hp
        have := p.1.1.isLt; omega⟩⟩,
      by intro ⟨j, i⟩; simp,
      by intro ⟨⟨u, v⟩, hp⟩
         simp only [E_v2, mem_filter, mem_univ, true_and] at hp
         apply Subtype.ext; apply Prod.ext <;> apply Prod.ext <;> simp [Fin.ext_iff, hp.1, hp.2]⟩, trivial⟩
  change E_all.card = 4 * r * (r - 1)
  rw [hpart, card_union_of_disjoint hd12v1_v2, card_union_of_disjoint hd12_v1,
    card_union_of_disjoint hd12, hc_h1, hc_h2, hc_v1, hc_v2]
  ring

/-- Erdős–Kelly counting identity for `P_r □ P_r` embedded in `Cay(Γ, S)`. -/
lemma erdos_kelly_identity {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 1 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) :
    let U : Finset Γ := Finset.univ.image f
    let W : Finset Γ := Finset.univ \ U
    let eWW : ℕ := ((W ×ˢ W).filter (fun p => p.2 - p.1 ∈ S)).card
    2 * (r * r) * S.card + eWW = Fintype.card Γ * S.card + 4 * r * (r - 1) := by
  classical
  let U : Finset Γ := Finset.univ.image f
  let W : Finset Γ := Finset.univ \ U
  have hU_card : U.card = r * r := by
    rw [card_image_of_injective _ hf.2.1]
    simp [Fintype.card_prod, Fintype.card_fin]
  have hW_card : W.card = Fintype.card Γ - r * r := by
    rw [Finset.card_sdiff_of_subset (subset_univ U), card_univ, hU_card]
  have hU_le : r * r ≤ Fintype.card Γ := by
    rw [← hU_card]; exact card_le_univ U
  have hdisj : Disjoint U W := disjoint_sdiff
  have hunion : U ∪ W = Finset.univ := union_sdiff_of_subset (subset_univ U)
  have hdeg_sum : ∀ X : Finset Γ,
      ((X ×ˢ Finset.univ).filter (fun p => p.2 - p.1 ∈ S)).card = X.card * S.card := by
    intro X
    have hbij : ((X ×ˢ Finset.univ).filter (fun p => p.2 - p.1 ∈ S)).card = (X ×ˢ S).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2 - p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_product, mem_univ, and_true] at hp ⊢
        exact ⟨hp.1, hp.2⟩
      · intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        refine Prod.ext h.1 ?_
        have hsub := h.2
        rw [h.1] at hsub
        exact sub_left_inj.mp hsub
      · intro q hq
        simp only [mem_product] at hq
        exact ⟨(q.1, q.1 + q.2), by simp [hq.1, hq.2], by simp⟩
    rw [hbij, card_product]
  have hsplit : ∀ X : Finset Γ,
      ((X ×ˢ U).filter (fun p => p.2 - p.1 ∈ S)).card +
      ((X ×ˢ W).filter (fun p => p.2 - p.1 ∈ S)).card = X.card * S.card := by
    intro X
    rw [← hdeg_sum X]
    have h1 : (X ×ˢ Finset.univ).filter (fun p => p.2 - p.1 ∈ S) =
        ((X ×ˢ U).filter (fun p => p.2 - p.1 ∈ S)) ∪
        ((X ×ˢ W).filter (fun p => p.2 - p.1 ∈ S)) := by
      ext ⟨x, y⟩
      simp only [mem_union, mem_filter, mem_product, mem_univ, and_true]
      have hy : y ∈ U ∨ y ∈ W := by
        rw [← mem_union, hunion]; exact mem_univ y
      tauto
    have h2 : Disjoint ((X ×ˢ U).filter (fun p => p.2 - p.1 ∈ S))
        ((X ×ˢ W).filter (fun p => p.2 - p.1 ∈ S)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [mem_filter, mem_product] at hp1 hp2
      exact Finset.disjoint_left.mp hdisj hp1.1.2 hp2.1.2
    rw [h1, card_union_of_disjoint h2]
  have heUU : ((U ×ˢ U).filter (fun p => p.2 - p.1 ∈ S)).card = 4 * r * (r - 1) := by
    rw [← card_grid_directed_edges r hr]
    symm
    refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, mem_product, U, mem_image] at hp ⊢
      exact ⟨⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, (hf.2.2 p.1 p.2).mp hp⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hf.2.1 h.1) (hf.2.1 h.2)
    · intro q hq
      simp only [mem_filter, mem_product, U, mem_image, mem_univ, true_and] at hq
      obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hS⟩ := hq
      refine ⟨(u, v), ?_, Prod.ext hu hv⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [hf.2.2 u v, hu, hv]
      exact hS
  have heUW_WU : ((U ×ˢ W).filter (fun p => p.2 - p.1 ∈ S)).card =
      ((W ×ˢ U).filter (fun p => p.2 - p.1 ∈ S)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
      have := hf.1.2 _ hp.2
      simpa [neg_sub] using this
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [mem_filter, mem_product] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [mem_filter, mem_product]
      refine ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩
      have := hf.1.2 _ hq.2
      simpa [neg_sub] using this
  have hU_eq := hsplit U
  have hW_eq := hsplit W
  rw [hU_card, heUU] at hU_eq
  rw [hW_card, ← heUW_WU] at hW_eq
  have hUW_total : (r * r + (Fintype.card Γ - r * r)) * S.card = Fintype.card Γ * S.card := by
    rw [Nat.add_sub_of_le hU_le]
  have hadd : r * r * S.card + (Fintype.card Γ - r * r) * S.card = Fintype.card Γ * S.card := by
    rw [← Nat.add_mul, hUW_total]
  linarith

/-- Erdős–Kelly inequality: `2 * r^2 * |S| ≤ |Γ| * |S| + 4 * r * (r - 1)`. -/
lemma erdos_kelly_ineq {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 1 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) :
    2 * (r * r) * S.card ≤ Fintype.card Γ * S.card + 4 * r * (r - 1) := by
  have h := erdos_kelly_identity hr hf
  omega

/-- Tightness: when `2 * r^2 * |S| = |Γ| * |S| + 4 * r * (r - 1)`, the complement `W = Γ \ f(V)`
is an independent set in `Cay(Γ, S)`. -/
lemma erdos_kelly_tight_indep {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 1 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (htight : 2 * (r * r) * S.card = Fintype.card Γ * S.card + 4 * r * (r - 1)) :
    ∀ x y : Γ, x ∉ Finset.univ.image f → y ∉ Finset.univ.image f → y - x ∉ S := by
  classical
  have h := erdos_kelly_identity hr hf
  have heWW0 : (((Finset.univ \ Finset.univ.image f) ×ˢ (Finset.univ \ Finset.univ.image f)).filter
      (fun p => p.2 - p.1 ∈ S)).card = 0 := by
    omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at heWW0
  intro x y hx hy hmem
  exact heWW0 (x := (x, y)) (by simp [hx, hy]) hmem

/-- Any inverse-closed finset `T` containing no involutions (`-s ≠ s`) has even cardinality. -/
lemma even_card_of_no_involution {Γ : Type*} [AddCommGroup Γ]
    (T : Finset Γ) (hT : ∀ s ∈ T, -s ∈ T ∧ -s ≠ s) : Even T.card := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hna := (hT a ha).1
      have hne_a := (hT a ha).2
      let T' := (T.erase a).erase (-a)
      have hsub : T' ⊂ T := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨(erase_subset _ _).trans (erase_subset _ _), ?_⟩
        intro heq
        have : a ∈ T' := heq ▸ ha
        simp [T'] at this
      have hT' : ∀ s ∈ T', -s ∈ T' ∧ -s ≠ s := by
        intro s hs
        simp only [T', mem_erase] at hs ⊢
        have h1 := hT s hs.2.2
        refine ⟨⟨?_, ?_, h1.1⟩, h1.2⟩
        · intro h; apply hs.2.1; exact neg_inj.mp h
        · intro h; apply hs.1; exact neg_eq_iff_eq_neg.mp h
      have hev := ih T' hsub hT'
      have hna_in : -a ∈ T.erase a := mem_erase.mpr ⟨hne_a, hna⟩
      have h1 : T'.card + 1 = (T.erase a).card := card_erase_add_one hna_in
      have h2 : (T.erase a).card + 1 = T.card := card_erase_add_one ha
      obtain ⟨k, hk⟩ := hev
      exact ⟨k + 1, by omega⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hne]

/-- If `S` is a connection set of odd cardinality, then `S` contains an involution `τ`
(`τ ≠ 0` and `τ + τ = 0`), and `2 ∣ Fintype.card Γ`. -/
lemma odd_card_exists_involution {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {S : Finset Γ} (hS : IsConnectionSet S) (hodd : Odd S.card) :
    (∃ τ ∈ S, τ + τ = 0) ∧ 2 ∣ Fintype.card Γ := by
  classical
  let I := S.filter (fun s => s + s = 0)
  let P := S.filter (fun s => s + s ≠ 0)
  have hP_even : Even P.card := by
    apply even_card_of_no_involution
    intro s hs
    simp only [P, mem_filter] at hs ⊢
    refine ⟨⟨hS.2 s hs.1, ?_⟩, ?_⟩
    · intro h; apply hs.2
      have := congrArg Neg.neg h
      simpa [neg_add] using this
    · intro h; apply hs.2
      rw [← eq_neg_iff_add_eq_zero]
      exact h.symm
  have hcard_sum : I.card + P.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun s => s + s = 0)
  have hI_pos : 0 < I.card := by
    obtain ⟨k, hk⟩ := hP_even
    obtain ⟨m, hm⟩ := hodd
    omega
  obtain ⟨τ, hτ⟩ := card_pos.mp hI_pos
  simp only [I, mem_filter] at hτ
  have hτ_ne : τ ≠ 0 := fun h => hS.1 (h ▸ hτ.1)
  have hord : addOrderOf τ = 2 := by
    have h2 : 2 • τ = 0 := by rw [two_nsmul]; exact hτ.2
    have hdvd : addOrderOf τ ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
    have hpos : 0 < addOrderOf τ := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite τ)
    have hne1 : addOrderOf τ ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero (x := τ)
      rw [h1, one_nsmul] at h0
      exact hτ_ne h0
    have hle : addOrderOf τ ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdvd2 : 2 ∣ Fintype.card Γ := by
    rw [← hord]
    exact addOrderOf_dvd_card
  exact ⟨⟨τ, hτ.1, hτ.2⟩, hdvd2⟩

/-- Master degree-restriction lemma from Erdős–Kelly + parity for `|Γ| < r * (r + 2)`. -/
lemma degree_classification {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (hlt : Fintype.card Γ < r * (r + 2)) :
    S.card = 4 ∨
    (r = 5 ∧ Fintype.card Γ = 34 ∧ S.card = 5) ∨
    (r = 3 ∧ Fintype.card Γ = 14 ∧ (S.card = 5 ∨ S.card = 6)) := by
  have hd4 : 4 ≤ S.card := card_S_ge_four hr hf
  have hek : 2 * (r * r) * S.card ≤ Fintype.card Γ * S.card + 4 * r * (r - 1) :=
    erdos_kelly_ineq (by omega) hf
  have hlin_z : ((r : ℤ) - 1) * (S.card : ℤ) ≤ 4 * (r : ℤ) := by
    have hek_z : (2 : ℤ) * (r : ℤ) * r * S.card ≤ (Fintype.card Γ : ℤ) * S.card + 4 * r * (r - 1) := by
      have hr1 : 1 ≤ r := by omega
      zify [hr1] at hek
      linarith
    have hlt_z : (Fintype.card Γ : ℤ) ≤ (r : ℤ) * r + 2 * r - 1 := by
      zify at hlt
      nlinarith
    have h1 : ((r : ℤ) - 1) * (((r : ℤ) - 1) * (S.card : ℤ)) ≤ ((r : ℤ) - 1) * (4 * (r : ℤ)) := by
      nlinarith
    have hr_pos : (0 : ℤ) < (r : ℤ) - 1 := by omega
    nlinarith
  by_cases hS4 : S.card = 4
  · exact Or.inl hS4
  · have hd5 : 5 ≤ S.card := by omega
    have hr_le5 : r ≤ 5 := by
      by_contra hgt
      have : (6 : ℤ) ≤ (r : ℤ) := by omega
      have : (5 : ℤ) ≤ (S.card : ℤ) := by omega
      nlinarith
    interval_cases r
    · have hd_le6 : S.card ≤ 6 := by omega
      have hN_ge : 14 ≤ Fintype.card Γ := by nlinarith
      have hN14 : Fintype.card Γ = 14 := by omega
      exact Or.inr (Or.inr ⟨rfl, hN14, by omega⟩)
    · have hd5_eq : S.card = 5 := by omega
      have hN_ge23 : 23 ≤ Fintype.card Γ := by nlinarith
      have h2dvd : 2 ∣ Fintype.card Γ :=
        (odd_card_exists_involution hf.1 (by rw [hd5_eq]; exact ⟨2, rfl⟩)).2
      omega
    · have hd5_eq : S.card = 5 := by omega
      have hN_ge34 : 34 ≤ Fintype.card Γ := by nlinarith
      have hN34 : Fintype.card Γ = 34 := by omega
      exact Or.inr (Or.inl ⟨rfl, hN34, hd5_eq⟩)

/-! ## Section 4: Lattice Packing Lower Bound for Affine Embeddings -/

/-- Any affine induced embedding `f (i, j) = c + i • h + j • v` of `P_r □ P_r` (`r ≥ 3`)
into `Cay(Γ, {±h, ±v})` with `⟨h, v⟩ = Γ` satisfies `|Γ| ≥ r * (r + 2)`. -/
lemma affine_lower_bound {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {h v c : Γ} {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (hS : S = {h, -h, v, -v})
    (hgen : AddSubgroup.closure (S : Set Γ) = ⊤)
    (haff : ∀ u : Fin r × Fin r, f u = c + u.1.val • h + u.2.val • v) :
    r * (r + 2) ≤ Fintype.card Γ := by
  classical
  let φ : ℤ × ℤ → Γ := fun p => p.1 • h + p.2 • v
  have hφ_sub : ∀ p q : ℤ × ℤ, φ (p.1 - q.1, p.2 - q.2) = φ p - φ q := by
    intro p q; simp only [φ, sub_zsmul]; abel
  have hφ_neg : ∀ x y : ℤ, φ (-x, -y) = -φ (x, y) := by
    intro x y; simp only [φ, neg_zsmul]; abel
  have hφ_diff : ∀ u w : Fin r × Fin r,
      f w - f u = φ ((w.1.val : ℤ) - (u.1.val : ℤ), (w.2.val : ℤ) - (u.2.val : ℤ)) := by
    intro u w
    rw [haff w, haff u]
    simp only [φ, sub_zsmul, natCast_zsmul]
    abel
  -- Step 1: φ avoids B_r \ {(0, 0)} where B_r = [-r, r]^2 \ {(±r, ±r)}
  have hφ_avoid : ∀ x y : ℤ,
      -(r : ℤ) ≤ x → x ≤ r → -(r : ℤ) ≤ y → y ≤ r →
      ¬((x = r ∨ x = -r) ∧ (y = r ∨ y = -r)) →
      (x, y) ≠ (0, 0) → φ (x, y) ≠ 0 := by
    have hpick : ∀ d : ℤ, -((r : ℤ) - 1) ≤ d → d ≤ (r : ℤ) - 1 →
        ∃ a b : Fin r, (a.val : ℤ) - (b.val : ℤ) = d := by
      intro d hd1 hd2
      by_cases h0 : 0 ≤ d
      · exact ⟨⟨d.toNat, by omega⟩, ⟨0, by omega⟩, by dsimp; omega⟩
      · exact ⟨⟨0, by omega⟩, ⟨(-d).toNat, by omega⟩, by dsimp; omega⟩
    intro x y hx1 hx2 hy1 hy2 hnc hne hzero
    by_cases hinner : -((r : ℤ) - 1) ≤ x ∧ x ≤ (r : ℤ) - 1 ∧ -((r : ℤ) - 1) ≤ y ∧ y ≤ (r : ℤ) - 1
    · obtain ⟨i1, i2, hi⟩ := hpick x hinner.1 hinner.2.1
      obtain ⟨j1, j2, hj⟩ := hpick y hinner.2.2.1 hinner.2.2.2
      have hdiff : f (i1, j1) - f (i2, j2) = 0 := by
        rw [hφ_diff, hi, hj, hzero]
      have heq := hf.2.1 (sub_eq_zero.mp hdiff)
      have : i1 = i2 ∧ j1 = j2 := Prod.mk.inj heq
      apply hne
      apply Prod.ext <;> omega
    · have hbd : (x = r ∧ -((r : ℤ) - 1) ≤ y ∧ y ≤ (r : ℤ) - 1) ∨
          (x = -r ∧ -((r : ℤ) - 1) ≤ y ∧ y ≤ (r : ℤ) - 1) ∨
          (y = r ∧ -((r : ℤ) - 1) ≤ x ∧ x ≤ (r : ℤ) - 1) ∨
          (y = -r ∧ -((r : ℤ) - 1) ≤ x ∧ x ≤ (r : ℤ) - 1) := by omega
      rcases hbd with ⟨rfl, hy1', hy2'⟩ | ⟨rfl, hy1', hy2'⟩ | ⟨rfl, hx1', hx2'⟩ | ⟨rfl, hx1', hx2'⟩
      · obtain ⟨j1, j2, hj⟩ := hpick y hy1' hy2'
        let u : Fin r × Fin r := (⟨0, by omega⟩, j2)
        let w : Fin r × Fin r := (⟨r - 1, by omega⟩, j1)
        have hnotadj : ¬ GridAdj r u w := by rw [gridAdj_iff]; simp [u, w, Fin.ext_iff]; omega
        have hmem : f w - f u ∈ S := by
          rw [hφ_diff]; simp only [u, w, hj, Nat.cast_zero, sub_zero]
          have heq : φ (((r - 1 : ℕ) : ℤ), y) = -h := by
            have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            rw [h1]
            have h2 : φ ((r : ℤ) - 1, y) = φ (r, y) - h := by
              simp only [φ, sub_zsmul, one_zsmul]; abel
            rw [h2, hzero, zero_sub]
          rw [heq, hS]; simp
        exact hnotadj ((hf.2.2 u w).mpr hmem)
      · obtain ⟨j1, j2, hj⟩ := hpick (-y) (by omega) (by omega)
        let u : Fin r × Fin r := (⟨0, by omega⟩, j2)
        let w : Fin r × Fin r := (⟨r - 1, by omega⟩, j1)
        have hnotadj : ¬ GridAdj r u w := by rw [gridAdj_iff]; simp [u, w, Fin.ext_iff]; omega
        have hmem : f w - f u ∈ S := by
          rw [hφ_diff]; simp only [u, w, hj, Nat.cast_zero, sub_zero]
          have hzero' : φ (r, -y) = 0 := by
            have : φ (r, -y) = -φ (-r, y) := by rw [← hφ_neg]; simp
            rw [this, hzero, neg_zero]
          have heq : φ (((r - 1 : ℕ) : ℤ), -y) = -h := by
            have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            rw [h1]
            have h2 : φ ((r : ℤ) - 1, -y) = φ (r, -y) - h := by
              simp only [φ, sub_zsmul, one_zsmul]; abel
            rw [h2, hzero', zero_sub]
          rw [heq, hS]; simp
        exact hnotadj ((hf.2.2 u w).mpr hmem)
      · obtain ⟨i1, i2, hi⟩ := hpick x hx1' hx2'
        let u : Fin r × Fin r := (i2, ⟨0, by omega⟩)
        let w : Fin r × Fin r := (i1, ⟨r - 1, by omega⟩)
        have hnotadj : ¬ GridAdj r u w := by rw [gridAdj_iff]; simp [u, w, Fin.ext_iff]; omega
        have hmem : f w - f u ∈ S := by
          rw [hφ_diff]; simp only [u, w, hi, Nat.cast_zero, sub_zero]
          have heq : φ (x, ((r - 1 : ℕ) : ℤ)) = -v := by
            have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            rw [h1]
            have h2 : φ (x, (r : ℤ) - 1) = φ (x, r) - v := by
              simp only [φ, sub_zsmul, one_zsmul]; abel
            rw [h2, hzero, zero_sub]
          rw [heq, hS]; simp
        exact hnotadj ((hf.2.2 u w).mpr hmem)
      · obtain ⟨i1, i2, hi⟩ := hpick (-x) (by omega) (by omega)
        let u : Fin r × Fin r := (i2, ⟨0, by omega⟩)
        let w : Fin r × Fin r := (i1, ⟨r - 1, by omega⟩)
        have hnotadj : ¬ GridAdj r u w := by rw [gridAdj_iff]; simp [u, w, Fin.ext_iff]; omega
        have hmem : f w - f u ∈ S := by
          rw [hφ_diff]; simp only [u, w, hi, Nat.cast_zero, sub_zero]
          have hzero' : φ (-x, r) = 0 := by
            have : φ (-x, r) = -φ (x, -r) := by rw [← hφ_neg]; simp
            rw [this, hzero, neg_zero]
          have heq : φ (-x, ((r - 1 : ℕ) : ℤ)) = -v := by
            have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
            rw [h1]
            have h2 : φ (-x, (r : ℤ) - 1) = φ (-x, r) - v := by
              simp only [φ, sub_zsmul, one_zsmul]; abel
            rw [h2, hzero', zero_sub]
          rw [heq, hS]; simp
        exact hnotadj ((hf.2.2 u w).mpr hmem)
  -- Step 2: Packing set K of size r*(r+2) - 1 with K - K ⊆ B_r
  let K1 : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (r - 1) ×ˢ Finset.Icc (0 : ℤ) r
  let K2 : Finset (ℤ × ℤ) := {(r : ℤ)} ×ˢ Finset.Icc (1 : ℤ) (r - 1)
  let K : Finset (ℤ × ℤ) := K1 ∪ K2
  have hK_disj : Disjoint K1 K2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [K1, K2, mem_product, mem_Icc, mem_singleton] at hp1 hp2
    omega
  have hK_card : K.card = r * (r + 2) - 1 := by
    rw [card_union_of_disjoint hK_disj]
    simp only [K1, K2, card_product, card_singleton, Int.card_Icc]
    have h1 : ((r : ℤ) - 1 + 1 - 0).toNat = r := by omega
    have h2 : ((r : ℤ) + 1 - 0).toNat = r + 1 := by omega
    have h3 : ((r : ℤ) - 1 + 1 - 1).toNat = r - 1 := by omega
    rw [h1, h2, h3]
    have hge1 : 1 ≤ r * (r + 2) := by nlinarith
    have hr1 : 1 ≤ r := by omega
    zify [hge1, hr1]; ring
  have hK_inj : Set.InjOn φ (K : Set (ℤ × ℤ)) := by
    intro p hp q hq heq
    by_contra hne
    have hdiff0 : φ (p.1 - q.1, p.2 - q.2) = 0 := by rw [hφ_sub, heq, sub_self]
    have hne0 : (p.1 - q.1, p.2 - q.2) ≠ (0, 0) := by
      intro h0; apply hne
      have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      exact Prod.ext (by omega) (by omega)
    simp only [K, K1, K2, mem_coe, mem_union, mem_product, mem_Icc, mem_singleton] at hp hq
    apply hφ_avoid (p.1 - q.1) (p.2 - q.2) (by omega) (by omega) (by omega) (by omega) ?_ hne0 hdiff0
    omega
  have hge_m1 : r * (r + 2) - 1 ≤ Fintype.card Γ := by
    calc r * (r + 2) - 1 = K.card := hK_card.symm
      _ = (K.image φ).card := (card_image_of_injOn hK_inj).symm
      _ ≤ (Finset.univ : Finset Γ).card := card_le_univ _
      _ = Fintype.card Γ := card_univ
  -- Step 3: Rule out equality |Γ| = r*(r+2) - 1 via tiling at (r, 0) and (r, r)
  by_contra hlt
  have heq_card : Fintype.card Γ = r * (r + 2) - 1 := by omega
  have hsurj : K.image φ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_image_of_injOn hK_inj, hK_card, heq_card]
  have hrm : φ (r, -r) = 0 := by
    have hmem : φ (r, 0) ∈ K.image φ := by rw [hsurj]; exact mem_univ _
    rw [mem_image] at hmem
    obtain ⟨p, hp, hpeq⟩ := hmem
    have hdiff0 : φ (r - p.1, -p.2) = 0 := by
      have hsub := hφ_sub (r, 0) p
      simpa [hpeq] using hsub
    simp only [K, K1, K2, mem_union, mem_product, mem_Icc, mem_singleton] at hp
    have hne0 : ((r : ℤ) - p.1, -p.2) ≠ (0, 0) := by
      intro h0
      have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      omega
    have hcorner : ((r : ℤ) - p.1 = r ∨ (r : ℤ) - p.1 = -r) ∧ (-p.2 = r ∨ -p.2 = -r) := by
      by_contra hnc
      exact hφ_avoid (r - p.1) (-p.2) (by omega) (by omega) (by omega) (by omega) hnc hne0 hdiff0
    have hp1 : p.1 = 0 := by omega
    have hp2 : p.2 = r := by omega
    rw [hp1, hp2] at hdiff0
    simpa using hdiff0
  have hrp : φ (r, r) = 0 := by
    have hmem : φ (r, r) ∈ K.image φ := by rw [hsurj]; exact mem_univ _
    rw [mem_image] at hmem
    obtain ⟨p, hp, hpeq⟩ := hmem
    have hdiff0 : φ (r - p.1, r - p.2) = 0 := by
      have hsub := hφ_sub (r, r) p
      simpa [hpeq] using hsub
    simp only [K, K1, K2, mem_union, mem_product, mem_Icc, mem_singleton] at hp
    have hne0 : ((r : ℤ) - p.1, (r : ℤ) - p.2) ≠ (0, 0) := by
      intro h0
      have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      omega
    have hcorner : ((r : ℤ) - p.1 = r ∨ (r : ℤ) - p.1 = -r) ∧ ((r : ℤ) - p.2 = r ∨ (r : ℤ) - p.2 = -r) := by
      by_contra hnc
      exact hφ_avoid (r - p.1) (r - p.2) (by omega) (by omega) (by omega) (by omega) hnc hne0 hdiff0
    have hp1 : p.1 = 0 := by omega
    have hp2 : p.2 = 0 := by omega
    rw [hp1, hp2] at hdiff0
    simpa using hdiff0
  have hrh_add : (r : ℕ) • h + (r : ℕ) • v = 0 := by
    simpa [φ, natCast_zsmul] using hrp
  have hrh_sub : (r : ℕ) • h - (r : ℕ) • v = 0 := by
    simpa [φ, neg_zsmul, natCast_zsmul, sub_eq_add_neg] using hrm
  have h2rh : (2 * r) • h = 0 := by
    rw [two_mul, add_nsmul]
    have := congrArg₂ (· + ·) hrh_add hrh_sub
    simpa using (show (r • h + r • v) + (r • h - r • v) = r • h + r • h by abel).symm.trans (by simpa using this)
  have h2rv : (2 * r) • v = 0 := by
    rw [two_mul, add_nsmul]
    have := congrArg₂ (· - ·) hrh_add hrh_sub
    simpa using (show (r • h + r • v) - (r • h - r • v) = r • v + r • v by abel).symm.trans (by simpa using this)
  have h2r_pos : 0 < 2 * r := by omega
  have : NeZero (2 * r) := ⟨Nat.ne_of_gt h2r_pos⟩
  let zsmulH : ℤ →+ Γ :=
    { toFun := fun n => n • h, map_zero' := zero_zsmul h, map_add' := fun a b => add_zsmul h a b }
  let zsmulV : ℤ →+ Γ :=
    { toFun := fun n => n • v, map_zero' := zero_zsmul v, map_add' := fun a b => add_zsmul v a b }
  let Φ1 : ZMod (2 * r) →+ Γ := ZMod.lift (2 * r) ⟨zsmulH, by
    change ((2 * r : ℕ) : ℤ) • h = 0; rw [natCast_zsmul]; exact h2rh⟩
  let Φ2 : ZMod (2 * r) →+ Γ := ZMod.lift (2 * r) ⟨zsmulV, by
    change ((2 * r : ℕ) : ℤ) • v = 0; rw [natCast_zsmul]; exact h2rv⟩
  let Φ : ZMod (2 * r) × ZMod (2 * r) →+ Γ := Φ1.coprod Φ2
  have hΦ_apply : ∀ a b : ℤ, Φ ((a : ZMod (2 * r)), (b : ZMod (2 * r))) = a • h + b • v := by
    intro a b
    simp [Φ, Φ1, Φ2, zsmulH, zsmulV]
  have hΦ_surj : Function.Surjective Φ := by
    intro g
    have hg : g ∈ AddSubgroup.closure (S : Set Γ) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction
      (p := fun g _ => ∃ p, Φ p = g) ?_ ?_ ?_ ?_ hg
    · intro s hs
      rw [hS] at hs
      simp only [mem_coe, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨(1, 0), by simpa using hΦ_apply 1 0⟩
      · exact ⟨(-1, 0), by simpa using hΦ_apply (-1) 0⟩
      · exact ⟨(0, 1), by simpa using hΦ_apply 0 1⟩
      · exact ⟨(0, -1), by simpa using hΦ_apply 0 (-1)⟩
    · exact ⟨0, map_zero Φ⟩
    · rintro x y _ _ ⟨px, rfl⟩ ⟨py, rfl⟩
      exact ⟨px + py, map_add Φ px py⟩
    · rintro x _ ⟨px, rfl⟩
      exact ⟨-px, map_neg Φ px⟩
  let w0 : ZMod (2 * r) × ZMod (2 * r) := ((r : ZMod (2 * r)), (r : ZMod (2 * r)))
  have hw0_ker : w0 ∈ Φ.ker := by
    rw [AddMonoidHom.mem_ker]
    have h1 := hΦ_apply (r : ℤ) (r : ℤ)
    simpa [w0, natCast_zsmul, hrh_add] using h1
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have h1 : ((r : ℕ) : ZMod (2 * r)) = 0 := congrArg Prod.fst h0
    have hdvd : (2 * r) ∣ r := (ZMod.natCast_eq_zero_iff r (2 * r)).mp h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hw0_two : w0 + w0 = 0 := by
    apply Prod.ext <;>
    · change ((r : ℕ) : ZMod (2 * r)) + ((r : ℕ) : ZMod (2 * r)) = 0
      rw [← Nat.cast_add, (show r + r = 2 * r by omega), ZMod.natCast_self]
  let H0 : AddSubgroup (ZMod (2 * r) × ZMod (2 * r)) := AddSubgroup.zmultiples w0
  have hH0_le : H0 ≤ Φ.ker := by
    rw [AddSubgroup.zmultiples_le]
    exact hw0_ker
  have hH0_card : Fintype.card H0 = 2 := by
    rw [Fintype.card_zmultiples]
    have h2 : 2 • w0 = 0 := by rw [two_nsmul]; exact hw0_two
    have hdvd : addOrderOf w0 ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
    have hpos : 0 < addOrderOf w0 := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite w0)
    have hne1 : addOrderOf w0 ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero (x := w0)
      rw [h1, one_nsmul] at h0
      exact hw0_ne h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hlagrange : Fintype.card Γ * Fintype.card Φ.ker = (2 * r) * (2 * r) := by
    have hquot : Fintype.card Φ.ker * Fintype.card ((ZMod (2 * r) × ZMod (2 * r)) ⧸ Φ.ker) =
        Fintype.card (ZMod (2 * r) × ZMod (2 * r)) := by
      have h1 := AddSubgroup.card_mul_index Φ.ker
      rw [AddSubgroup.index_eq_card] at h1
      simpa [Nat.card_eq_fintype_card] using h1
    have hequiv : ((ZMod (2 * r) × ZMod (2 * r)) ⧸ Φ.ker) ≃+ Γ :=
      QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj
    rw [← Fintype.card_congr hequiv.toEquiv, mul_comm]
    simpa [Fintype.card_prod, ZMod.card] using hquot
  have h2dvd_ker : 2 ∣ Fintype.card Φ.ker := by
    have hd := AddSubgroup.card_dvd_of_le hH0_le
    simpa [hH0_card] using hd
  obtain ⟨m, hm⟩ := h2dvd_ker
  have hmul_eq : Fintype.card Γ * m = 2 * (r * r) := by
    rw [hm] at hlagrange
    nlinarith
  rw [heq_card] at hmul_eq
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hmul_eq; nlinarith
  have hm1 : m ≠ 1 := by intro h; rw [h, mul_one] at hmul_eq; nlinarith
  have hm2 : 2 ≤ m := by omega
  have h1 : 1 ≤ r * (r + 2) := by nlinarith
  have hge : 2 * (r * (r + 2) - 1) ≤ (r * (r + 2) - 1) * m := by nlinarith
  zify [h1] at hge hmul_eq
  nlinarith

/-! ## Section 5: Classification of Degree-4 Connection Sets & Cardinality Bounds -/

/-- If `Γ` is generated by 2 elements of orders dividing `m` and `n`, then `|Γ| ∣ m * n`. -/
lemma card_dvd_of_gen2 {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {a b : Γ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : m • a = 0) (hb : n • b = 0)
    (hgen : AddSubgroup.closure ({a, b} : Set Γ) = ⊤) :
    Fintype.card Γ ∣ m * n := by
  classical
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let zA : ℤ →+ Γ := { toFun := fun k => k • a, map_zero' := zero_zsmul a, map_add' := fun x y => add_zsmul a x y }
  let zB : ℤ →+ Γ := { toFun := fun k => k • b, map_zero' := zero_zsmul b, map_add' := fun x y => add_zsmul b x y }
  let Φ1 : ZMod m →+ Γ := ZMod.lift m ⟨zA, by change ((m : ℕ) : ℤ) • a = 0; rw [natCast_zsmul]; exact ha⟩
  let Φ2 : ZMod n →+ Γ := ZMod.lift n ⟨zB, by change ((n : ℕ) : ℤ) • b = 0; rw [natCast_zsmul]; exact hb⟩
  let Φ : ZMod m × ZMod n →+ Γ := Φ1.coprod Φ2
  have hsurj : Function.Surjective Φ := by
    intro g
    have hg : g ∈ AddSubgroup.closure ({a, b} : Set Γ) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction (p := fun g _ => ∃ p, Φ p = g) ?_ ?_ ?_ ?_ hg
    · intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact ⟨(1, 0), by simp only [Φ, AddMonoidHom.coprod_apply, map_zero, add_zero, Φ1]; rw [show (1 : ZMod m) = ((1 : ℤ) : ZMod m) by simp, ZMod.lift_coe]; simp [zA]⟩
      · exact ⟨(0, 1), by simp only [Φ, AddMonoidHom.coprod_apply, map_zero, zero_add, Φ2]; rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp, ZMod.lift_coe]; simp [zB]⟩
    · exact ⟨0, map_zero Φ⟩
    · rintro x y _ _ ⟨px, rfl⟩ ⟨py, rfl⟩; exact ⟨px + py, map_add Φ px py⟩
    · rintro x _ ⟨px, rfl⟩; exact ⟨-px, map_neg Φ px⟩
  have hquot : Fintype.card Φ.ker * Fintype.card ((ZMod m × ZMod n) ⧸ Φ.ker) =
      Fintype.card (ZMod m × ZMod n) := by
    have h1 := AddSubgroup.card_mul_index Φ.ker
    rw [AddSubgroup.index_eq_card] at h1
    simpa [Nat.card_eq_fintype_card] using h1
  have hequiv : ((ZMod m × ZMod n) ⧸ Φ.ker) ≃+ Γ :=
    QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj
  rw [Fintype.card_congr hequiv.toEquiv, Fintype.card_prod, ZMod.card, ZMod.card] at hquot
  exact ⟨Fintype.card Φ.ker, by linarith⟩

/-- If `Γ` is generated by 3 elements of orders dividing `m, n, k`, then `|Γ| ∣ m * n * k`. -/
lemma card_dvd_of_gen3 {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {a b c : Γ} {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (ha : m • a = 0) (hb : n • b = 0) (hc : k • c = 0)
    (hgen : AddSubgroup.closure ({a, b, c} : Set Γ) = ⊤) :
    Fintype.card Γ ∣ m * n * k := by
  classical
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let zA : ℤ →+ Γ := { toFun := fun t => t • a, map_zero' := zero_zsmul a, map_add' := fun x y => add_zsmul a x y }
  let zB : ℤ →+ Γ := { toFun := fun t => t • b, map_zero' := zero_zsmul b, map_add' := fun x y => add_zsmul b x y }
  let zC : ℤ →+ Γ := { toFun := fun t => t • c, map_zero' := zero_zsmul c, map_add' := fun x y => add_zsmul c x y }
  let Φ1 : ZMod m →+ Γ := ZMod.lift m ⟨zA, by change ((m : ℕ) : ℤ) • a = 0; rw [natCast_zsmul]; exact ha⟩
  let Φ2 : ZMod n →+ Γ := ZMod.lift n ⟨zB, by change ((n : ℕ) : ℤ) • b = 0; rw [natCast_zsmul]; exact hb⟩
  let Φ3 : ZMod k →+ Γ := ZMod.lift k ⟨zC, by change ((k : ℕ) : ℤ) • c = 0; rw [natCast_zsmul]; exact hc⟩
  let Φ : (ZMod m × ZMod n) × ZMod k →+ Γ := (Φ1.coprod Φ2).coprod Φ3
  have hsurj : Function.Surjective Φ := by
    intro g
    have hg : g ∈ AddSubgroup.closure ({a, b, c} : Set Γ) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction (p := fun g _ => ∃ p, Φ p = g) ?_ ?_ ?_ ?_ hg
    · intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨((1, 0), 0), by simp only [Φ, AddMonoidHom.coprod_apply, map_zero, add_zero, Φ1]; rw [show (1 : ZMod m) = ((1 : ℤ) : ZMod m) by simp, ZMod.lift_coe]; simp [zA]⟩
      · exact ⟨((0, 1), 0), by simp only [Φ, AddMonoidHom.coprod_apply, map_zero, zero_add, add_zero, Φ2]; rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp, ZMod.lift_coe]; simp [zB]⟩
      · exact ⟨((0, 0), 1), by simp only [Φ, AddMonoidHom.coprod_apply, map_zero, zero_add, Φ3]; rw [show (1 : ZMod k) = ((1 : ℤ) : ZMod k) by simp, ZMod.lift_coe]; simp [zC]⟩
    · exact ⟨0, map_zero Φ⟩
    · rintro x y _ _ ⟨px, rfl⟩ ⟨py, rfl⟩; exact ⟨px + py, map_add Φ px py⟩
    · rintro x _ ⟨px, rfl⟩; exact ⟨-px, map_neg Φ px⟩
  have hquot : Fintype.card Φ.ker * Fintype.card (((ZMod m × ZMod n) × ZMod k) ⧸ Φ.ker) =
      Fintype.card ((ZMod m × ZMod n) × ZMod k) := by
    have h1 := AddSubgroup.card_mul_index Φ.ker
    rw [AddSubgroup.index_eq_card] at h1
    simpa [Nat.card_eq_fintype_card] using h1
  have hequiv : (((ZMod m × ZMod n) × ZMod k) ⧸ Φ.ker) ≃+ Γ :=
    QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj
  rw [Fintype.card_congr hequiv.toEquiv, Fintype.card_prod, Fintype.card_prod,
    ZMod.card, ZMod.card, ZMod.card] at hquot
  exact ⟨Fintype.card Φ.ker, by linarith⟩

/-- If `Γ` is generated by 4 involutions, then `|Γ| ∣ 16`. -/
lemma card_dvd_16_of_gen4_inv {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {a b c d : Γ} (ha : a + a = 0) (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0)
    (hgen : AddSubgroup.closure ({a, b, c, d} : Set Γ) = ⊤) :
    Fintype.card Γ ∣ 16 := by
  classical
  let mk : (x : Γ) → (x + x = 0) → ZMod 2 →+ Γ := fun x hx =>
    ZMod.lift 2 ⟨{ toFun := fun t => t • x, map_zero' := zero_zsmul x, map_add' := fun u v => add_zsmul x u v },
      by change ((2 : ℕ) : ℤ) • x = 0; rw [natCast_zsmul, two_nsmul]; exact hx⟩
  have hmk1 : ∀ (x : Γ) (hx : x + x = 0), mk x hx 1 = x := by
    intro x hx
    simp only [mk]
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by simp, ZMod.lift_coe]
    simp
  let Φ : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) →+ Γ :=
    ((mk a ha).coprod (mk b hb)).coprod ((mk c hc).coprod (mk d hd))
  have hsurj : Function.Surjective Φ := by
    intro g
    have hg : g ∈ AddSubgroup.closure ({a, b, c, d} : Set Γ) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction (p := fun g _ => ∃ p, Φ p = g) ?_ ?_ ?_ ?_ hg
    · intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨((1, 0), (0, 0)), by simp [Φ, hmk1]⟩
      · exact ⟨((0, 1), (0, 0)), by simp [Φ, hmk1]⟩
      · exact ⟨((0, 0), (1, 0)), by simp [Φ, hmk1]⟩
      · exact ⟨((0, 0), (0, 1)), by simp [Φ, hmk1]⟩
    · exact ⟨0, map_zero Φ⟩
    · rintro x y _ _ ⟨px, rfl⟩ ⟨py, rfl⟩; exact ⟨px + py, map_add Φ px py⟩
    · rintro x _ ⟨px, rfl⟩; exact ⟨-px, map_neg Φ px⟩
  have hquot : Fintype.card Φ.ker * Fintype.card (((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ⧸ Φ.ker) =
      Fintype.card ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) := by
    have h1 := AddSubgroup.card_mul_index Φ.ker
    rw [AddSubgroup.index_eq_card] at h1
    simpa [Nat.card_eq_fintype_card] using h1
  have hequiv : (((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ⧸ Φ.ker) ≃+ Γ :=
    QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj
  rw [Fintype.card_congr hequiv.toEquiv] at hquot
  simp only [Fintype.card_prod, ZMod.card] at hquot
  exact ⟨Fintype.card Φ.ker, by linarith⟩

/-- Every connection set `S` of size 4 is either:
(1) four involutions, (2) one non-involution inverse pair and two distinct involutions,
or (3) two non-involution inverse pairs. -/
lemma classify_deg4_connection_set {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {S : Finset Γ} (hS : IsConnectionSet S) (hcard : S.card = 4) :
    (∃ i1 i2 i3 i4 : Γ, S = {i1, i2, i3, i4} ∧
      i1 + i1 = 0 ∧ i2 + i2 = 0 ∧ i3 + i3 = 0 ∧ i4 + i4 = 0) ∨
    (∃ a i1 i2 : Γ, S = {a, -a, i1, i2} ∧
      a + a ≠ 0 ∧ i1 + i1 = 0 ∧ i2 + i2 = 0 ∧ i1 ≠ i2 ∧
      a ≠ i1 ∧ a ≠ i2 ∧ -a ≠ i1 ∧ -a ≠ i2) ∨
    (∃ a b : Γ, S = {a, -a, b, -b} ∧
      a + a ≠ 0 ∧ b + b ≠ 0 ∧ b ≠ a ∧ b ≠ -a) := by
  classical
  let I := S.filter (fun s => s + s = 0)
  let P := S.filter (fun s => s + s ≠ 0)
  have hIP : I ∪ P = S := by
    ext x; simp only [I, P, mem_union, mem_filter]; by_cases h : x + x = 0 <;> simp [h]
  have hsum : I.card + P.card = 4 := by
    rw [← hcard]; exact Finset.card_filter_add_card_filter_not (fun s => s + s = 0)
  have hP_even : Even P.card := by
    apply even_card_of_no_involution
    intro s hs
    simp only [P, mem_filter] at hs ⊢
    refine ⟨⟨hS.2 s hs.1, ?_⟩, ?_⟩
    · intro h; apply hs.2; have := congrArg Neg.neg h; simpa [neg_add] using this
    · intro h; apply hs.2; rw [← eq_neg_iff_add_eq_zero]; exact h.symm
  obtain ⟨k, hk⟩ := hP_even
  have hk_le : k ≤ 2 := by omega
  interval_cases k
  · -- P.card = 0, I.card = 4
    left
    have hP0 : P = ∅ := card_eq_zero.mp (by omega)
    have hI4 : I = S := by rw [← hIP, hP0, union_empty]
    have hIcard : I.card = 4 := by omega
    obtain ⟨i1, hi1, s1, h1, hc1⟩ := Finset.card_eq_succ.mp hIcard
    obtain ⟨i2, hi2, s2, h2, hc2⟩ := Finset.card_eq_succ.mp hc1
    obtain ⟨i3, hi3, s3, h3, hc3⟩ := Finset.card_eq_succ.mp hc2
    obtain ⟨i4, h4⟩ := Finset.card_eq_one.mp hc3
    have hSeq : S = {i1, i2, i3, i4} := by
      rw [← hI4, ← h1, ← h2, ← h3, h4]
    have hall : ∀ x ∈ S, x + x = 0 := by
      intro x hx; rw [← hI4] at hx; exact (mem_filter.mp hx).2
    refine ⟨i1, i2, i3, i4, hSeq, ?_, ?_, ?_, ?_⟩ <;> apply hall <;> simp [hSeq]
  · -- P.card = 2, I.card = 2
    right; left
    have hP2 : P.card = 2 := by omega
    have hI2 : I.card = 2 := by omega
    obtain ⟨a, haP⟩ := card_pos.mp (show 0 < P.card by omega)
    have haS : a ∈ S := (mem_filter.mp haP).1
    have ha2 : a + a ≠ 0 := (mem_filter.mp haP).2
    have hnaP : -a ∈ P := by
      rw [mem_filter]
      refine ⟨hS.2 a haS, ?_⟩
      intro h; apply ha2; have := congrArg Neg.neg h; simpa [neg_add] using this
    have hne_a : a ≠ -a := by intro h; apply ha2; rw [← eq_neg_iff_add_eq_zero]; exact h
    have hPeq : P = {a, -a} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [card_pair hne_a, hP2]
    obtain ⟨i1, i2, hi12, hIeq⟩ := Finset.card_eq_two.mp hI2
    have hi1_in_I : i1 ∈ I := by rw [hIeq]; simp
    have hi2_in_I : i2 ∈ I := by rw [hIeq]; simp
    have hi1_inv : i1 + i1 = 0 := (mem_filter.mp hi1_in_I).2
    have hi2_inv : i2 + i2 = 0 := (mem_filter.mp hi2_in_I).2
    have hSeq : S = {a, -a, i1, i2} := by
      rw [← hIP, hIeq, hPeq]
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    refine ⟨a, i1, i2, hSeq, ha2, hi1_inv, hi2_inv, hi12, ?_, ?_, ?_, ?_⟩
    · intro h; apply ha2; rw [h]; exact hi1_inv
    · intro h; apply ha2; rw [h]; exact hi2_inv
    · intro h; apply ha2; have := congrArg Neg.neg h; simp only [neg_neg] at this; rw [this]; have := congrArg Neg.neg hi1_inv; simpa [neg_add] using this
    · intro h; apply ha2; have := congrArg Neg.neg h; simp only [neg_neg] at this; rw [this]; have := congrArg Neg.neg hi2_inv; simpa [neg_add] using this
  · -- P.card = 4, I.card = 0
    right; right
    have hI0 : I = ∅ := card_eq_zero.mp (by omega)
    have hPeq : P = S := by rw [← hIP, hI0, empty_union]
    have hP4 : P.card = 4 := by omega
    obtain ⟨a, haP⟩ := card_pos.mp (show 0 < P.card by omega)
    have haS : a ∈ S := (mem_filter.mp haP).1
    have ha2 : a + a ≠ 0 := (mem_filter.mp haP).2
    have hne_a : a ≠ -a := by intro h; apply ha2; rw [← eq_neg_iff_add_eq_zero]; exact h
    let Q := (S.erase a).erase (-a)
    have hQcard : Q.card = 2 := by
      have hna_in : -a ∈ S.erase a := mem_erase.mpr ⟨hne_a.symm, hS.2 a haS⟩
      have h1 : Q.card + 1 = (S.erase a).card := card_erase_add_one hna_in
      have h2 : (S.erase a).card + 1 = S.card := card_erase_add_one haS
      omega
    obtain ⟨b, hbQ⟩ := card_pos.mp (show 0 < Q.card by omega)
    have hbS : b ∈ S := (mem_erase.mp (mem_erase.mp hbQ).2).2
    have hb_ne_a : b ≠ a := (mem_erase.mp (mem_erase.mp hbQ).2).1
    have hb_ne_na : b ≠ -a := (mem_erase.mp hbQ).1
    have hbP : b ∈ P := by rw [hPeq]; exact hbS
    have hb2 : b + b ≠ 0 := (mem_filter.mp hbP).2
    have hne_b : b ≠ -b := by intro h; apply hb2; rw [← eq_neg_iff_add_eq_zero]; exact h
    have hnbQ : -b ∈ Q := by
      simp only [Q, mem_erase]
      refine ⟨?_, ?_, hS.2 b hbS⟩
      · intro h; apply hb_ne_a; exact neg_inj.mp h
      · intro h; apply hb_ne_na; exact neg_eq_iff_eq_neg.mp h
    have hQeq : Q = {b, -b} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · rw [card_pair hne_b, hQcard]
    have hSeq : S = {a, -a, b, -b} := by
      ext x
      constructor
      · intro hx
        by_cases h1 : x = a
        · simp [h1]
        · by_cases h2 : x = -a
          · simp [h2]
          · have hxQ : x ∈ Q := by simp [Q, h1, h2, hx]
            rw [hQeq] at hxQ
            simp only [mem_insert, mem_singleton] at hxQ ⊢
            tauto
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact haS
        · exact hS.2 a haS
        · exact hbS
        · exact hS.2 b hbS
    exact ⟨a, b, hSeq, ha2, hb2, hb_ne_a, hb_ne_na⟩

/-- Helper: at an interior vertex `(i, j)` of `P_r □ P_r`, when `|S| = 4`, the four neighbor
differences `{f uN - f u, f uS - f u, f uW - f u, f uE - f u}` equal `S` and are pairwise distinct. -/
lemma interior_diffs_eq_S {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {r : ℕ} {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) (hS4 : S.card = 4)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < r) (hj1 : 1 ≤ j) (hj2 : j + 1 < r) :
    let u : Fin r × Fin r := (⟨i, by omega⟩, ⟨j, by omega⟩)
    let sN := f (⟨i - 1, by omega⟩, ⟨j, by omega⟩) - f u
    let sS := f (⟨i + 1, by omega⟩, ⟨j, by omega⟩) - f u
    let sW := f (⟨i, by omega⟩, ⟨j - 1, by omega⟩) - f u
    let sE := f (⟨i, by omega⟩, ⟨j + 1, by omega⟩) - f u
    ({sN, sS, sW, sE} : Finset Γ) = S ∧
    sN ≠ sS ∧ sN ≠ sW ∧ sN ≠ sE ∧ sS ≠ sW ∧ sS ≠ sE ∧ sW ≠ sE := by
  classical
  let u : Fin r × Fin r := (⟨i, by omega⟩, ⟨j, by omega⟩)
  let uN : Fin r × Fin r := (⟨i - 1, by omega⟩, ⟨j, by omega⟩)
  let uS : Fin r × Fin r := (⟨i + 1, by omega⟩, ⟨j, by omega⟩)
  let uW : Fin r × Fin r := (⟨i, by omega⟩, ⟨j - 1, by omega⟩)
  let uE : Fin r × Fin r := (⟨i, by omega⟩, ⟨j + 1, by omega⟩)
  have hne : ∀ x y : Fin r × Fin r, x ≠ y → f x - f u ≠ f y - f u := by
    intro x y hxy h; exact hxy (hf.2.1 (sub_left_inj.mp h))
  have h12 : f uN - f u ≠ f uS - f u := hne _ _ (by intro h; simp [uN, uS, Prod.ext_iff, Fin.ext_iff] at h)
  have h13 : f uN - f u ≠ f uW - f u := hne _ _ (by intro h; simp [uN, uW, Prod.ext_iff, Fin.ext_iff] at h; omega)
  have h14 : f uN - f u ≠ f uE - f u := hne _ _ (by intro h; simp [uN, uE, Prod.ext_iff, Fin.ext_iff] at h)
  have h23 : f uS - f u ≠ f uW - f u := hne _ _ (by intro h; simp [uS, uW, Prod.ext_iff, Fin.ext_iff] at h)
  have h24 : f uS - f u ≠ f uE - f u := hne _ _ (by intro h; simp [uS, uE, Prod.ext_iff, Fin.ext_iff] at h)
  have h34 : f uW - f u ≠ f uE - f u := hne _ _ (by intro h; simp [uW, uE, Prod.ext_iff, Fin.ext_iff] at h)
  have hsub : ({f uN - f u, f uS - f u, f uW - f u, f uE - f u} : Finset Γ) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hf.2.2 u uN).mp (by rw [gridAdj_iff]; right; exact ⟨rfl, Or.inr (by dsimp [u, uN]; omega)⟩)
    · exact (hf.2.2 u uS).mp (by rw [gridAdj_iff]; right; exact ⟨rfl, Or.inl (by dsimp [u, uS])⟩)
    · exact (hf.2.2 u uW).mp (by rw [gridAdj_iff]; left; exact ⟨rfl, Or.inr (by dsimp [u, uW]; omega)⟩)
    · exact (hf.2.2 u uE).mp (by rw [gridAdj_iff]; left; exact ⟨rfl, Or.inl (by dsimp [u, uE])⟩)
  have hcard : ({f uN - f u, f uS - f u, f uW - f u, f uE - f u} : Finset Γ).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  have heq : ({f uN - f u, f uS - f u, f uW - f u, f uE - f u} : Finset Γ) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hS4])
  exact ⟨heq, h12, h13, h14, h23, h24, h34⟩

/-- When `|S| = 4`, the neighborhood of `(1, 1)` is `S` and is an independent set, so `Cay(Γ, S)`
is triangle-free: for all `x, y ∈ S`, `x - y ∉ S`. -/
lemma deg4_triangle_free {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) (hS4 : S.card = 4) :
    ∀ x ∈ S, ∀ y ∈ S, x - y ∉ S := by
  have hint := interior_diffs_eq_S hf hS4 (i := 1) (j := 1) (by omega) (by omega) (by omega) (by omega)
  let u : Fin r × Fin r := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let uN : Fin r × Fin r := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let uS : Fin r × Fin r := (⟨2, by omega⟩, ⟨1, by omega⟩)
  let uW : Fin r × Fin r := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let uE : Fin r × Fin r := (⟨1, by omega⟩, ⟨2, by omega⟩)
  have hmem : ∀ s ∈ S, ∃ v ∈ ({uN, uS, uW, uE} : Finset (Fin r × Fin r)), f v - f u = s := by
    intro s hs
    rw [← hint.1] at hs
    simp only [mem_insert, mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨uN, by simp, rfl⟩
    · exact ⟨uS, by simp, rfl⟩
    · exact ⟨uW, by simp, rfl⟩
    · exact ⟨uE, by simp, rfl⟩
  intro x hx y hy hxy
  obtain ⟨vx, hvx, rfl⟩ := hmem x hx
  obtain ⟨vy, hvy, rfl⟩ := hmem y hy
  have hdiff : (f vx - f u) - (f vy - f u) = f vx - f vy := by abel
  rw [hdiff] at hxy
  have hadj : GridAdj r vy vx := (hf.2.2 vy vx).mpr hxy
  simp only [mem_insert, mem_singleton] at hvx hvy
  rw [gridAdj_iff] at hadj
  rcases hvx with rfl | rfl | rfl | rfl <;> rcases hvy with rfl | rfl | rfl | rfl <;>
    simp [uN, uS, uW, uE, Fin.ext_iff] at hadj

/-- Helper: for any `r ≥ 3` and `r^2 < N < r*(r+2)`, `N` cannot divide `16`. -/
lemma not_dvd_16_of_grid_range {r N : ℕ} (hr : 3 ≤ r) (hgt : r * r < N) (hlt : N < r * (r + 2))
    (hdvd : N ∣ 16) : False := by
  have hle16 : N ≤ 16 := Nat.le_of_dvd (by omega) hdvd
  by_cases hr4 : 4 ≤ r
  · nlinarith
  · have hr3 : r = 3 := by omega
    subst hr3
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
    have hk1 : k ≠ 1 := by intro h; rw [h, mul_one] at hk; omega
    have hk2 : 2 ≤ k := by omega
    nlinarith

/-- Elimination of degree-4 hosts with 4 involutions for all `r ≥ 3` and `|Γ| < r*(r+2)`. -/
lemma no_deg4_four_involutions {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (hlt : Fintype.card Γ < r * (r + 2))
    (hgen : AddSubgroup.closure (S : Set Γ) = ⊤)
    {i1 i2 i3 i4 : Γ} (hS : S = {i1, i2, i3, i4})
    (h1 : i1 + i1 = 0) (h2 : i2 + i2 = 0) (h3 : i3 + i3 = 0) (h4 : i4 + i4 = 0) :
    False := by
  have hgen' : AddSubgroup.closure ({i1, i2, i3, i4} : Set Γ) = ⊤ := by
    simpa [hS] using hgen
  exact not_dvd_16_of_grid_range hr (card_host_gt_sq hr hf) hlt
    (card_dvd_16_of_gen4_inv h1 h2 h3 h4 hgen')

/-- An `InteriorWheel` packages the 4 orthogonal neighbors `v 0..3` (N, E, S, W) and 4 diagonal
corners `c 0..3` (NE, SE, SW, NW) around an interior grid vertex `u`, avoiding repeated
coordinate arithmetic in case splits. -/
structure InteriorWheel (r : ℕ) (u : Fin r × Fin r) where
  v : Fin 4 → Fin r × Fin r
  c : Fin 4 → Fin r × Fin r
  v_inj : Function.Injective v
  adj_u : ∀ k : Fin 4, GridAdj r u (v k)
  c_ne_u : ∀ k : Fin 4, c k ≠ u
  adj_c_left : ∀ k : Fin 4, GridAdj r (v k) (c k)
  adj_c_right : ∀ k : Fin 4, GridAdj r (v (k + 1)) (c k)
  not_adj_c_opp1 : ∀ k : Fin 4, ¬GridAdj r (v (k + 2)) (c k)
  not_adj_c_opp2 : ∀ k : Fin 4, ¬GridAdj r (v (k + 3)) (c k)
  not_adj_c_opp_c : ∀ k : Fin 4, ¬GridAdj r (c (k + 2)) (c k)
  not_adj_v_v : ∀ k l : Fin 4, ¬GridAdj r (v k) (v l)

/-- Construct the `InteriorWheel` around any interior vertex `(i, j)` (`1 ≤ i < r-1, 1 ≤ j < r-1`). -/
def mkInteriorWheel {r : ℕ} {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < r) (hj1 : 1 ≤ j) (hj2 : j + 1 < r) :
    InteriorWheel r (⟨i, by omega⟩, ⟨j, by omega⟩) where
  v := ![
    (⟨i - 1, by omega⟩, ⟨j, by omega⟩),
    (⟨i, by omega⟩, ⟨j + 1, by omega⟩),
    (⟨i + 1, by omega⟩, ⟨j, by omega⟩),
    (⟨i, by omega⟩, ⟨j - 1, by omega⟩)
  ]
  c := ![
    (⟨i - 1, by omega⟩, ⟨j + 1, by omega⟩),
    (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩),
    (⟨i + 1, by omega⟩, ⟨j - 1, by omega⟩),
    (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
  ]
  v_inj := by
    intro k l h
    fin_cases k <;> fin_cases l <;>
      first | rfl | (exfalso; simp [Prod.ext_iff, Fin.ext_iff] at h; first | done | omega)
  adj_u := by
    intro k; fin_cases k <;> rw [gridAdj_iff]
    · right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
    · left; exact ⟨rfl, Or.inl (by dsimp)⟩
    · right; exact ⟨rfl, Or.inl (by dsimp)⟩
    · left; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
  c_ne_u := by
    intro k; fin_cases k <;> (intro h; simp [Prod.ext_iff, Fin.ext_iff] at h; first | done | omega)
  adj_c_left := by
    intro k; fin_cases k <;> rw [gridAdj_iff]
    · left; exact ⟨rfl, Or.inl (by dsimp)⟩
    · right; exact ⟨rfl, Or.inl (by dsimp)⟩
    · left; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
    · right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
  adj_c_right := by
    intro k; fin_cases k <;> rw [gridAdj_iff]
    · right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
    · left; exact ⟨rfl, Or.inl (by dsimp)⟩
    · right; exact ⟨rfl, Or.inl (by dsimp)⟩
    · left; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
  not_adj_c_opp1 := by
    intro k; fin_cases k <;> (rw [gridAdj_iff]; simp [Fin.ext_iff]) <;> omega
  not_adj_c_opp2 := by
    intro k; fin_cases k <;> (rw [gridAdj_iff]; simp [Fin.ext_iff]) <;> omega
  not_adj_c_opp_c := by
    intro k; fin_cases k <;> (rw [gridAdj_iff]; simp [Fin.ext_iff]) <;> omega
  not_adj_v_v := by
    intro k l; fin_cases k <;> fin_cases l <;> (rw [gridAdj_iff]; simp [Fin.ext_iff]) <;> omega

/-- When `|S| = 4`, the 4 neighbor differences of any `InteriorWheel` biject onto `S`. -/
lemma wheel_diffs_bij {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {r : ℕ} {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) (hS4 : S.card = 4)
    {u : Fin r × Fin r} (W : InteriorWheel r u) :
    (∀ s ∈ S, ∃ k : Fin 4, f (W.v k) - f u = s) ∧
    Function.Injective (fun k : Fin 4 => f (W.v k) - f u) := by
  have hinj : Function.Injective (fun k : Fin 4 => f (W.v k) - f u) := by
    intro k l h
    exact W.v_inj (hf.2.1 (sub_left_inj.mp h))
  have hsub : (Finset.univ.image (fun k : Fin 4 => f (W.v k) - f u)) ⊆ S := by
    intro s hs
    rw [mem_image] at hs
    obtain ⟨k, _, rfl⟩ := hs
    exact (hf.2.2 u (W.v k)).mp (W.adj_u k)
  have heq : Finset.univ.image (fun k : Fin 4 => f (W.v k) - f u) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hS4])
  refine ⟨?_, hinj⟩
  intro s hs
  rw [← heq, mem_image] at hs
  obtain ⟨k, _, hk⟩ := hs
  exact ⟨k, hk⟩

/-- On any `InteriorWheel`, two distinct elements `p, q ∈ S` lie at indices `k₁ ≠ k₂ : Fin 4`:
either opposite (`k₂ = k₁ + 2`), or consecutive (`k₂ = k₁ + 1` or `k₁ = k₂ + 1`). -/
lemma wheel_index_trichotomy (k₁ k₂ : Fin 4) (hne : k₁ ≠ k₂) :
    k₂ = k₁ + 2 ∨ k₂ = k₁ + 1 ∨ k₁ = k₂ + 1 := by
  fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide

/-- No two distinct neighbors on an `InteriorWheel` can be open twins in `P_r □ P_r`. -/
lemma wheel_no_open_twins {r : ℕ} {u : Fin r × Fin r} (W : InteriorWheel r u)
    {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂)
    (htwin : ∀ w : Fin r × Fin r, GridAdj r (W.v k₁) w ↔ GridAdj r (W.v k₂) w) : False := by
  have hstep : ∀ k : Fin 4, (k + 3) + 1 = k ∧ (k + 3) + 2 = k + 1 := by
    intro k; fin_cases k <;> exact ⟨rfl, rfl⟩
  rcases wheel_index_trichotomy k₁ k₂ hne with rfl | rfl | rfl
  · exact W.not_adj_c_opp1 k₁ ((htwin (W.c k₁)).mp (W.adj_c_left k₁))
  · obtain ⟨h1, h2⟩ := hstep k₁
    have hadj1 := W.adj_c_right (k₁ + 3)
    rw [h1] at hadj1
    have hnadj2 := W.not_adj_c_opp1 (k₁ + 3)
    rw [h2] at hnadj2
    exact hnadj2 ((htwin (W.c (k₁ + 3))).mp hadj1)
  · obtain ⟨h1, h2⟩ := hstep k₂
    have hadj1 := W.adj_c_right (k₂ + 3)
    rw [h1] at hadj1
    have hnadj2 := W.not_adj_c_opp1 (k₂ + 3)
    rw [h2] at hnadj2
    exact hnadj2 ((htwin (W.c (k₂ + 3))).mpr hadj1)

/-- Helper for `no_deg4_one_pair_two_involutions`: when `3 • a = i1 + i2`, every corner
between `s ∈ {a, -a}` and `j ∈ {i1, i2}` is forced to `s + j`. -/
private lemma r3_one_pair_corner_forced {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {S : Finset Γ} {f : Fin 3 × Fin 3 → Γ}
    (hf : IsInducedCayleyEmbedding 3 S f)
    {a i1 i2 : Γ} (hS : S = {a, -a, i1, i2})
    (ha2 : a + a ≠ 0) (hi1 : i1 + i1 = 0) (hi2 : i2 + i2 = 0) (hi12 : i1 ≠ i2)
    (ha_i1 : a ≠ i1) (ha_i2 : a ≠ i2) (hna_i1 : -a ≠ i1) (hna_i2 : -a ≠ i2)
    (hi1_ne0 : i1 ≠ 0) (hi2_ne0 : i2 ≠ 0)
    (h3a12 : a + a + a = i1 + i2)
    {u x y z : Fin 3 × Fin 3} {s j : Γ}
    (hs : s = a ∨ s = -a) (hj : j = i1 ∨ j = i2)
    (hfx : f x - f u = s) (hfy : f y - f u = j)
    (hzu : z ≠ u) (hxz : GridAdj 3 x z) (hyz : GridAdj 3 y z) :
    f z - f u = s + j := by
  have hneg_i1 : -i1 = i1 := (eq_neg_iff_add_eq_zero.mpr hi1).symm
  have hneg_i2 : -i2 = i2 := (eq_neg_iff_add_eq_zero.mpr hi2).symm
  set t1 := f z - f x with ht1_def
  set t2 := f z - f y with ht2_def
  have ht1 : t1 ∈ S := (hf.2.2 x z).mp hxz
  have ht2 : t2 ∈ S := (hf.2.2 y z).mp hyz
  have hfz1 : f z - f u = s + t1 := by rw [ht1_def, ← hfx]; abel
  have hrel : s + t1 = j + t2 := by
    have hfz2 : f z - f u = j + t2 := by rw [ht2_def, ← hfy]; abel
    rw [← hfz1, hfz2]
  have h3s : s + s + s = i1 + i2 := by
    rcases hs with rfl | rfl
    · exact h3a12
    · calc -a + -a + -a = -(a + a + a) := by abel
        _ = -(i1 + i2) := by rw [h3a12]
        _ = i1 + i2 := by rw [neg_add, hneg_i1, hneg_i2]
  have h2s : s + s ≠ 0 := by
    rcases hs with rfl | rfl; exact ha2
    intro h; apply ha2; have := congrArg Neg.neg h; simpa [neg_add] using this
  have hs_i1 : s ≠ i1 := by rcases hs with rfl | rfl; exact ha_i1; exact hna_i1
  have hs_i2 : s ≠ i2 := by rcases hs with rfl | rfl; exact ha_i2; exact hna_i2
  have hS' : S = {s, -s, i1, i2} := by
    rw [hS]; rcases hs with rfl | rfl
    · rfl
    · ext w; simp only [mem_insert, mem_singleton, neg_neg]; tauto
  rw [hS'] at ht1 ht2; simp only [mem_insert, mem_singleton] at ht1 ht2
  rw [hfz1]
  rcases hj with hj | hj
  · rw [hj] at hrel ⊢
    rcases ht1 with h1 | h1 | h1 | h1
    · rw [h1] at hrel; exfalso
      rcases ht2 with h2 | h2 | h2 | h2
      · rw [h2] at hrel; exact hs_i1 (add_right_cancel hrel)
      · rw [h2] at hrel
        have : s + s + s = i1 := by
          calc s + s + s = (s + s) + s := rfl
            _ = (i1 + -s) + s := by rw [hrel]
            _ = i1 := by abel
        rw [h3s] at this; exact hi2_ne0 (by simpa using congrArg (· - i1) this)
      · rw [h2, hi1] at hrel; exact h2s hrel
      · rw [h2] at hrel
        have : s + s = s + s + s := hrel.trans h3s.symm
        have hs0 : s = 0 := by simpa using congrArg (· - (s + s)) this.symm
        exact h2s (by rw [hs0, add_zero])
    · exfalso; apply hzu; apply hf.2.1; exact sub_eq_zero.mp (by rw [hfz1, h1, add_neg_cancel])
    · rw [h1]
    · rw [h1] at hrel; exfalso
      rcases ht2 with h2 | h2 | h2 | h2
      · rw [h2] at hrel
        exact hi12 (by
          calc i1 = (i1 + s) - s := by abel
            _ = (s + i2) - s := by rw [← hrel]
            _ = i2 := by abel)
      · rw [h2] at hrel
        have h2se : s + s = i1 + i2 := by
          calc s + s = (s + i2) - i2 + s := by abel
            _ = (i1 + -s) - i2 + s := by rw [hrel]
            _ = i1 + -i2 := by abel
            _ = i1 + i2 := by rw [hneg_i2]
        have hs0 : s = 0 := by simpa using congrArg (· - (s + s)) (h2se.trans h3s.symm).symm
        exact h2s (by rw [hs0, add_zero])
      · rw [h2, hi1] at hrel
        exact hs_i2 (by
          calc s = (s + i2) - i2 := by abel
            _ = -i2 := by rw [hrel, zero_sub]
            _ = i2 := hneg_i2)
      · rw [h2] at hrel; exact hs_i1 (add_right_cancel hrel)
  · rw [hj] at hrel ⊢
    rcases ht1 with h1 | h1 | h1 | h1
    · rw [h1] at hrel; exfalso
      rcases ht2 with h2 | h2 | h2 | h2
      · rw [h2] at hrel; exact hs_i2 (add_right_cancel hrel)
      · rw [h2] at hrel
        have : s + s + s = i2 := by
          calc s + s + s = (s + s) + s := rfl
            _ = (i2 + -s) + s := by rw [hrel]
            _ = i2 := by abel
        rw [h3s] at this; exact hi1_ne0 (by simpa using congrArg (· - i2) this)
      · rw [h2] at hrel
        have : s + s = s + s + s := by
          calc s + s = i2 + i1 := hrel
            _ = i1 + i2 := by abel
            _ = s + s + s := h3s.symm
        have hs0 : s = 0 := by simpa using congrArg (· - (s + s)) this.symm
        exact h2s (by rw [hs0, add_zero])
      · rw [h2, hi2] at hrel; exact h2s hrel
    · exfalso; apply hzu; apply hf.2.1; exact sub_eq_zero.mp (by rw [hfz1, h1, add_neg_cancel])
    · rw [h1] at hrel; exfalso
      rcases ht2 with h2 | h2 | h2 | h2
      · rw [h2] at hrel
        exact hi12 (by
          calc i1 = (s + i1) - s := by abel
            _ = (i2 + s) - s := by rw [hrel]
            _ = i2 := by abel)
      · rw [h2] at hrel
        have h2se : s + s = i1 + i2 := by
          calc s + s = (s + i1) - i1 + s := by abel
            _ = (i2 + -s) - i1 + s := by rw [hrel]
            _ = i2 + -i1 := by abel
            _ = i1 + i2 := by rw [hneg_i1]; abel
        have hs0 : s = 0 := by simpa using congrArg (· - (s + s)) (h2se.trans h3s.symm).symm
        exact h2s (by rw [hs0, add_zero])
      · rw [h2] at hrel; exact hs_i2 (add_right_cancel hrel)
      · rw [h2, hi2] at hrel
        exact hs_i1 (by
          calc s = (s + i1) - i1 := by abel
            _ = -i1 := by rw [hrel, zero_sub]
            _ = i1 := hneg_i1)
    · rw [h1]

/-- Elimination of degree-4 hosts with 1 inverse pair and 2 involutions for all `r ≥ 3`
and `|Γ| < r * (r + 2)`. -/
lemma no_deg4_one_pair_two_involutions {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (hlt : Fintype.card Γ < r * (r + 2))
    (hgen : AddSubgroup.closure (S : Set Γ) = ⊤)
    {a i1 i2 : Γ} (hS : S = {a, -a, i1, i2})
    (ha2 : a + a ≠ 0) (hi1 : i1 + i1 = 0) (hi2 : i2 + i2 = 0) (hi12 : i1 ≠ i2)
    (ha_i1 : a ≠ i1) (ha_i2 : a ≠ i2) (hna_i1 : -a ≠ i1) (hna_i2 : -a ≠ i2) :
    False := by
  have hna : a ≠ -a := by intro h; apply ha2; rw [← eq_neg_iff_add_eq_zero]; exact h
  have hS4 : S.card = 4 := by simp [hS, hna, ha_i1, ha_i2, hna_i1, hna_i2, hi12]
  have hgen3 : AddSubgroup.closure ({a, i1, i2} : Set Γ) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ AddSubgroup.closure (S : Set Γ) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction (p := fun y _ => y ∈ AddSubgroup.closure ({a, i1, i2} : Set Γ))
      ?_ (AddSubgroup.zero_mem _) (fun _ _ _ _ => AddSubgroup.add_mem _) (fun _ _ => AddSubgroup.neg_mem _) hx
    intro s hs; rw [hS] at hs; simp only [mem_coe, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (by simp))
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.subset_closure (by simp)
  have hneg_i1 : -i1 = i1 := (eq_neg_iff_add_eq_zero.mpr hi1).symm
  have hneg_i2 : -i2 = i2 := (eq_neg_iff_add_eq_zero.mpr hi2).symm
  have hnot_4a : 4 • a ≠ 0 := by
    intro h4a
    exact not_dvd_16_of_grid_range hr (card_host_gt_sq hr hf) hlt
      (card_dvd_of_gen3 (m := 4) (n := 2) (k := 2) (by omega) (by omega) (by omega) h4a
        (by rw [two_nsmul]; exact hi1) (by rw [two_nsmul]; exact hi2) hgen3)
  -- Key lemma: on ANY InteriorWheel, a and -a must be opposite (k2 = k1 + 2),
  -- and the other two indices carry i1 and i2.
  have h_wheel_opp : ∀ {u : Fin r × Fin r} (W : InteriorWheel r u),
      ∃ k : Fin 4, f (W.v k) - f u = a ∧ f (W.v (k + 2)) - f u = -a ∧
        ((f (W.v (k + 1)) - f u = i1 ∧ f (W.v (k + 3)) - f u = i2) ∨
         (f (W.v (k + 1)) - f u = i2 ∧ f (W.v (k + 3)) - f u = i1)) := by
    intro u W
    have ⟨hsurj, hinj⟩ := wheel_diffs_bij hf hS4 W
    obtain ⟨ka, hka⟩ := hsurj a (by rw [hS]; simp)
    obtain ⟨kna, hkna⟩ := hsurj (-a) (by rw [hS]; simp)
    have hkne : ka ≠ kna := fun h => hna (hka.symm.trans (h ▸ hkna))
    -- Rule out consecutive placement of a and -a
    have hno_consec : ∀ k : Fin 4,
        (f (W.v k) - f u = a ∧ f (W.v (k + 1)) - f u = -a) ∨
        (f (W.v k) - f u = -a ∧ f (W.v (k + 1)) - f u = a) → False := by
      intro k hk
      -- Other two indices k+2, k+3 must be {i1, i2}
      have hoth : ∀ s ∈ ({i1, i2} : Finset Γ),
          f (W.v (k + 2)) - f u = s ∨ f (W.v (k + 3)) - f u = s := by
        intro s hs
        obtain ⟨ks, hks⟩ := hsurj s (by rw [hS]; simp only [mem_insert, mem_singleton] at hs ⊢; tauto)
        have hks0 : ks ≠ k := by
          intro h; rw [h] at hks; simp only [mem_insert, mem_singleton] at hs
          rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hs with rfl | rfl <;>
            first | exact ha_i1 (h1.symm.trans hks) | exact ha_i2 (h1.symm.trans hks)
                  | exact hna_i1 (h1.symm.trans hks) | exact hna_i2 (h1.symm.trans hks)
        have hks1 : ks ≠ k + 1 := by
          intro h; rw [h] at hks; simp only [mem_insert, mem_singleton] at hs
          rcases hk with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hs with rfl | rfl <;>
            first | exact ha_i1 (h2.symm.trans hks) | exact ha_i2 (h2.symm.trans hks)
                  | exact hna_i1 (h2.symm.trans hks) | exact hna_i2 (h2.symm.trans hks)
        have h23 : ks = k + 2 ∨ ks = k + 3 := by fin_cases k <;> fin_cases ks <;> simp_all
        rcases h23 with rfl | rfl; exact Or.inl hks; exact Or.inr hks
      -- Corner z = W.c k is adjacent to W.v k and W.v (k+1), not u, not W.v (k+2), not W.v (k+3)
      let z := W.c k
      have hnot_i : ∀ s ∈ ({i1, i2} : Finset Γ), (f z - f u) - s ∉ S := by
        intro s hs hmem
        rcases hoth s hs with h2 | h3
        · apply W.not_adj_c_opp1 k
          rw [hf.2.2 (W.v (k + 2)) z]
          have : f z - f (W.v (k + 2)) = (f z - f u) - s := by rw [← h2]; abel
          rw [this]; exact hmem
        · apply W.not_adj_c_opp2 k
          rw [hf.2.2 (W.v (k + 3)) z]
          have : f z - f (W.v (k + 3)) = (f z - f u) - s := by rw [← h3]; abel
          rw [this]; exact hmem
      have hcore : ∀ (x y : Fin r × Fin r),
          f x - f u = a → f y - f u = -a → GridAdj r x z → GridAdj r y z → False := by
        intro x y hfx hfy hxz hyz
        set t1 := f z - f x with ht1_def
        set t2 := f z - f y with ht2_def
        have ht1 : t1 ∈ S := (hf.2.2 x z).mp hxz
        have ht2 : t2 ∈ S := (hf.2.2 y z).mp hyz
        have hfz1 : f z - f u = a + t1 := by rw [ht1_def, ← hfx]; abel
        have hrel : a + t1 = -a + t2 := by
          have hfz2 : f z - f u = -a + t2 := by rw [ht2_def, ← hfy]; abel
          rw [← hfz1, hfz2]
        rw [hS] at ht1 ht2; simp only [mem_insert, mem_singleton] at ht1 ht2
        rcases ht1 with h1 | h1 | h1 | h1
        · rw [h1] at hfz1 hrel
          rcases ht2 with h2 | h2 | h2 | h2
          · rw [h2, neg_add_cancel] at hrel; exact ha2 hrel
          · apply hnot_4a
            rw [h2] at hrel
            have h4 : (a + a) + (a + a) = 0 := by
              calc (a + a) + (a + a) = (-a + -a) + (a + a) := by rw [hrel]
                _ = 0 := by abel
            simpa [show (4 : ℕ) • a = (a + a) + (a + a) by
              rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, two_nsmul]] using h4
          · apply hnot_i i1 (by simp)
            rw [hfz1]; rw [h2] at hrel
            have : a + a - i1 = -a := by rw [hrel]; abel
            rw [this, hS]; simp
          · apply hnot_i i2 (by simp)
            rw [hfz1]; rw [h2] at hrel
            have : a + a - i2 = -a := by rw [hrel]; abel
            rw [this, hS]; simp
        · apply W.c_ne_u k; apply hf.2.1; apply sub_eq_zero.mp
          rw [hfz1, h1, add_neg_cancel]
        · apply hnot_i i1 (by simp); rw [hfz1, h1, add_sub_cancel_right, hS]; simp
        · apply hnot_i i2 (by simp); rw [hfz1, h1, add_sub_cancel_right, hS]; simp
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcore (W.v k) (W.v (k + 1)) h1 h2 (W.adj_c_left k) (W.adj_c_right k)
      · exact hcore (W.v (k + 1)) (W.v k) h2 h1 (W.adj_c_right k) (W.adj_c_left k)
    rcases wheel_index_trichotomy ka kna hkne with rfl | rfl | rfl
    · -- Opposite: kna = ka + 2. Determine ka + 1 and ka + 3.
      have hmem1 : f (W.v (ka + 1)) - f u ∈ S := (hf.2.2 u _).mp (W.adj_u (ka + 1))
      have hmem3 : f (W.v (ka + 3)) - f u ∈ S := (hf.2.2 u _).mp (W.adj_u (ka + 3))
      have h1_ne_a : f (W.v (ka + 1)) - f u ≠ a := fun h => by
        have := hinj (h.trans hka.symm); fin_cases ka <;> simp at this
      have h1_ne_na : f (W.v (ka + 1)) - f u ≠ -a := fun h => by
        have := hinj (h.trans hkna.symm); fin_cases ka <;> simp at this
      have h3_ne_a : f (W.v (ka + 3)) - f u ≠ a := fun h => by
        have := hinj (h.trans hka.symm); fin_cases ka <;> simp at this
      have h3_ne_na : f (W.v (ka + 3)) - f u ≠ -a := fun h => by
        have := hinj (h.trans hkna.symm); fin_cases ka <;> simp at this
      have h13_ne : f (W.v (ka + 1)) - f u ≠ f (W.v (ka + 3)) - f u := fun h => by
        have := hinj h; fin_cases ka <;> simp at this
      rw [hS] at hmem1 hmem3; simp only [mem_insert, mem_singleton] at hmem1 hmem3
      refine ⟨ka, hka, hkna, ?_⟩
      rcases hmem1 with h1 | h1 | h1 | h1 <;> rcases hmem3 with h3 | h3 | h3 | h3 <;>
        first | exact absurd h1 h1_ne_a | exact absurd h1 h1_ne_na
              | exact absurd h3 h3_ne_a | exact absurd h3 h3_ne_na
              | exact absurd (h1.trans h3.symm) h13_ne
              | exact Or.inl ⟨h1, h3⟩ | exact Or.inr ⟨h1, h3⟩
    · exact absurd (Or.inl ⟨hka, hkna⟩) (hno_consec ka)
    · exact absurd (Or.inr ⟨hkna, hka⟩) (hno_consec kna)
  -- Split on r ≥ 4 vs r = 3
  by_cases hr4 : 4 ≤ r
  · -- r ≥ 4: alternating involution path of length 3 creates a false edge!
    let W11 := mkInteriorWheel (r := r) (i := 1) (j := 1) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨k11, h11a, h11na, h11inv⟩ := h_wheel_opp W11
    -- Helper: given an interior wheel W_next whose neighbor at index j_prev is u_prev with diff in {i1, i2},
    -- the opposite neighbor at index j_prev + 2 has the OTHER involution, creating a false edge!
    have hpath_contra : ∀ (v0 v1 v2 v3 : Fin r × Fin r) (W2 : InteriorWheel r v2) (k_back : Fin 4),
        W2.v k_back = v1 → W2.v (k_back + 2) = v3 → ¬GridAdj r v0 v3 →
        ((f v0 - f v1 = i1 ∧ f v2 - f v1 = i2) ∨ (f v0 - f v1 = i2 ∧ f v2 - f v1 = i1)) → False := by
      intro v0 v1 v2 v3 W2 k_back hkb hkf hnadj h012
      obtain ⟨k2, h2a, h2na, h2inv⟩ := h_wheel_opp W2
      -- f v1 - f v2 is an involution, so k_back ≠ k2 and k_back ≠ k2 + 2
      have hback_inv : f v1 - f v2 = i1 ∨ f v1 - f v2 = i2 := by
        have hneg : f v1 - f v2 = -(f v2 - f v1) := by abel
        rcases h012 with ⟨_, h⟩ | ⟨_, h⟩
        · right; rw [hneg, h, hneg_i2]
        · left; rw [hneg, h, hneg_i1]
      have hkb_ne_a : k_back ≠ k2 := by
        intro h; rw [← h, hkb] at h2a
        rcases hback_inv with h1 | h2
        · exact ha_i1 (h2a.symm.trans h1)
        · exact ha_i2 (h2a.symm.trans h2)
      have hkb_ne_na : k_back ≠ k2 + 2 := by
        intro h; rw [← h, hkb] at h2na
        rcases hback_inv with h1 | h2
        · exact hna_i1 (h2na.symm.trans h1)
        · exact hna_i2 (h2na.symm.trans h2)
      -- Thus {f v1 - f v2, f v3 - f v2} = {i1, i2}
      have h13 : (f v1 - f v2 = i1 ∧ f v3 - f v2 = i2) ∨ (f v1 - f v2 = i2 ∧ f v3 - f v2 = i1) := by
        have hcases : (k_back = k2 + 1 ∧ k_back + 2 = k2 + 3) ∨ (k_back = k2 + 3 ∧ k_back + 2 = k2 + 1) := by
          fin_cases k2 <;> fin_cases k_back <;> simp_all
        rcases hcases with ⟨h1, h3⟩ | ⟨h1, h3⟩
        · rw [← h1, hkb, ← h3, hkf] at h2inv; exact h2inv
        · rw [← h1, hkb, ← h3, hkf] at h2inv
          rcases h2inv with ⟨hA, hB⟩ | ⟨hA, hB⟩; exact Or.inr ⟨hB, hA⟩; exact Or.inl ⟨hB, hA⟩
      -- Now f v3 - f v0 = (f v3 - f v2) + (f v2 - f v1) - (f v0 - f v1) ∈ {i1, i2} ⊆ S!
      apply hnadj
      rw [hf.2.2 v0 v3]
      have hsum : f v3 - f v0 = (f v3 - f v2) + (f v2 - f v1) - (f v0 - f v1) := by abel
      have hneg : f v1 - f v2 = -(f v2 - f v1) := by abel
      rw [hsum]
      rcases h012 with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rcases h13 with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exfalso; apply hi12; rw [← h1, hneg, h2, hneg_i2]
      · rw [h3, h2, h0]; have : i1 + i2 - i1 = i2 := by abel
        rw [this, hS]; simp
      · rw [h3, h2, h0]; have : i2 + i1 - i2 = i1 := by abel
        rw [this, hS]; simp
      · exfalso; apply hi12; rw [hneg, h2, hneg_i1] at h1; exact h1
    -- Apply hpath_contra horizontally (if k11 ∈ {0, 2}) or vertically (if k11 ∈ {1, 3})
    fin_cases k11
    · -- k11 = 0: E=(1,2) and W=(1,0) carry {i1, i2}
      let W12 := mkInteriorWheel (r := r) (i := 1) (j := 2) (by omega) (by omega) (by omega) (by omega)
      have hinv : (f (⟨1, by omega⟩, ⟨0, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1 ∧
                   f (⟨1, by omega⟩, ⟨2, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2) ∨
                  (f (⟨1, by omega⟩, ⟨0, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2 ∧
                   f (⟨1, by omega⟩, ⟨2, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1) := by
        rcases h11inv with ⟨hE, hW⟩ | ⟨hE, hW⟩
        · exact Or.inr ⟨by simpa [W11, mkInteriorWheel] using hW, by simpa [W11, mkInteriorWheel] using hE⟩
        · exact Or.inl ⟨by simpa [W11, mkInteriorWheel] using hW, by simpa [W11, mkInteriorWheel] using hE⟩
      exact hpath_contra (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
        (⟨1, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨3, by omega⟩) W12 3 rfl rfl
        (by rw [gridAdj_iff]; simp [Fin.ext_iff]) hinv
    · -- k11 = 1: S=(2,1) and N=(0,1) carry {i1, i2}
      let W21 := mkInteriorWheel (r := r) (i := 2) (j := 1) (by omega) (by omega) (by omega) (by omega)
      have hinv : (f (⟨0, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1 ∧
                   f (⟨2, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2) ∨
                  (f (⟨0, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2 ∧
                   f (⟨2, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1) := by
        rcases h11inv with ⟨hS', hN⟩ | ⟨hS', hN⟩
        · exact Or.inr ⟨by simpa [W11, mkInteriorWheel] using hN, by simpa [W11, mkInteriorWheel] using hS'⟩
        · exact Or.inl ⟨by simpa [W11, mkInteriorWheel] using hN, by simpa [W11, mkInteriorWheel] using hS'⟩
      exact hpath_contra (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
        (⟨2, by omega⟩, ⟨1, by omega⟩) (⟨3, by omega⟩, ⟨1, by omega⟩) W21 0 rfl rfl
        (by rw [gridAdj_iff]; simp [Fin.ext_iff]) hinv
    · -- k11 = 2: W=(1,0) and E=(1,2) carry {i1, i2}
      let W12 := mkInteriorWheel (r := r) (i := 1) (j := 2) (by omega) (by omega) (by omega) (by omega)
      have hinv : (f (⟨1, by omega⟩, ⟨0, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1 ∧
                   f (⟨1, by omega⟩, ⟨2, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2) ∨
                  (f (⟨1, by omega⟩, ⟨0, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2 ∧
                   f (⟨1, by omega⟩, ⟨2, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1) := by
        rcases h11inv with ⟨hW, hE⟩ | ⟨hW, hE⟩
        · exact Or.inl ⟨by simpa [W11, mkInteriorWheel] using hW, by simpa [W11, mkInteriorWheel] using hE⟩
        · exact Or.inr ⟨by simpa [W11, mkInteriorWheel] using hW, by simpa [W11, mkInteriorWheel] using hE⟩
      exact hpath_contra (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
        (⟨1, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨3, by omega⟩) W12 3 rfl rfl
        (by rw [gridAdj_iff]; simp [Fin.ext_iff]) hinv
    · -- k11 = 3: N=(0,1) and S=(2,1) carry {i1, i2}
      let W21 := mkInteriorWheel (r := r) (i := 2) (j := 1) (by omega) (by omega) (by omega) (by omega)
      have hinv : (f (⟨0, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1 ∧
                   f (⟨2, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2) ∨
                  (f (⟨0, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i2 ∧
                   f (⟨2, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = i1) := by
        rcases h11inv with ⟨hN, hS'⟩ | ⟨hN, hS'⟩
        · exact Or.inl ⟨by simpa [W11, mkInteriorWheel] using hN, by simpa [W11, mkInteriorWheel] using hS'⟩
        · exact Or.inr ⟨by simpa [W11, mkInteriorWheel] using hN, by simpa [W11, mkInteriorWheel] using hS'⟩
      exact hpath_contra (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
        (⟨2, by omega⟩, ⟨1, by omega⟩) (⟨3, by omega⟩, ⟨1, by omega⟩) W21 0 rfl rfl
        (by rw [gridAdj_iff]; simp [Fin.ext_iff]) hinv
  · -- r = 3: subgroup H = {0, i1, i2, i1+i2} has order 4, so |Γ| = 12 and 3•a ∈ H
    classical
    have hr3 : r = 3 := by omega
    subst hr3
    let H : AddSubgroup Γ := AddSubgroup.closure ({i1, i2} : Set Γ)
    have hH_elems : (H : Set Γ) = {0, i1, i2, i1 + i2} := by
      ext x
      constructor
      · intro hx
        refine AddSubgroup.closure_induction
          (p := fun y _ => y ∈ ({0, i1, i2, i1 + i2} : Set Γ)) ?_ (by simp) ?_ ?_ hx
        · intro s hs; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢; tauto
        · intro x y _ _ hx hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
          rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy]
          · left; simp
          · right; left; simp
          · right; right; left; simp
          · right; right; right; simp
          · right; left; simp
          · left; exact hi1
          · right; right; right; rfl
          · right; right; left
            calc i1 + (i1 + i2) = (i1 + i1) + i2 := by abel
              _ = i2 := by rw [hi1, zero_add]
          · right; right; left; simp
          · right; right; right; abel
          · left; exact hi2
          · right; left
            calc i2 + (i1 + i2) = i1 + (i2 + i2) := by abel
              _ = i1 := by rw [hi2, add_zero]
          · right; right; right; simp
          · right; right; left
            calc (i1 + i2) + i1 = (i1 + i1) + i2 := by abel
              _ = i2 := by rw [hi1, zero_add]
          · right; left
            calc (i1 + i2) + i2 = i1 + (i2 + i2) := by abel
              _ = i1 := by rw [hi2, add_zero]
          · left
            calc (i1 + i2) + (i1 + i2) = (i1 + i1) + (i2 + i2) := by abel
              _ = 0 := by rw [hi1, hi2, add_zero]
        · intro x _ hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with hx | hx | hx | hx <;> rw [hx]
          · left; simp
          · right; left; exact hneg_i1
          · right; right; left; exact hneg_i2
          · right; right; right; rw [neg_add, hneg_i1, hneg_i2]
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx | hx <;> rw [hx]
        · exact H.zero_mem
        · exact AddSubgroup.subset_closure (by simp)
        · exact AddSubgroup.subset_closure (by simp)
        · exact H.add_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
    have hi1_ne0 : i1 ≠ 0 := fun h => hf.1.1 (by rw [hS]; simp [h])
    have hi2_ne0 : i2 ≠ 0 := fun h => hf.1.1 (by rw [hS]; simp [h])
    have hi12_ne0 : i1 + i2 ≠ 0 := by
      intro h; apply hi12
      calc i1 = i1 + (i2 + i2) := by rw [hi2, add_zero]
        _ = (i1 + i2) + i2 := by abel
        _ = i2 := by rw [h, zero_add]
    have hH_card : Fintype.card H = 4 := by
      have heq : (Finset.univ.filter (fun x : Γ => x ∈ H)) = {0, i1, i2, i1 + i2} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        change x ∈ (H : Set Γ) ↔ _; rw [hH_elems]; simp
      have hc : ({0, i1, i2, i1 + i2} : Finset Γ).card = 4 := by
        have h1 : (0 : Γ) ≠ i1 := hi1_ne0.symm
        have h2 : (0 : Γ) ≠ i2 := hi2_ne0.symm
        have h3 : (0 : Γ) ≠ i1 + i2 := hi12_ne0.symm
        have h4 : i1 ≠ i1 + i2 := by intro h; apply hi2_ne0; simpa using congrArg (· - i1) h.symm
        have h5 : i2 ≠ i1 + i2 := by intro h; apply hi1_ne0; simpa using congrArg (· - i2) h.symm
        simp [h1, h2, h3, hi12, h4, h5]
      rw [Fintype.card_subtype, heq, hc]
    have hmul_idx : 4 * Fintype.card (Γ ⧸ H) = Fintype.card Γ := by
      have h1 := AddSubgroup.card_mul_index H
      rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hH_card] at h1
      exact h1
    have hgt : 9 < Fintype.card Γ := card_host_gt_sq (by omega) hf
    have hqcard : Fintype.card (Γ ⧸ H) = 3 := by omega
    have h3a_mem : 3 • a ∈ H := by
      have h0 : (3 : ℕ) • (QuotientAddGroup.mk a : Γ ⧸ H) = 0 := by
        rw [← hqcard]; exact card_nsmul_eq_zero
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
      exact h0
    have h3a_cases : a + a + a = 0 ∨ a + a + a = i1 ∨ a + a + a = i2 ∨ a + a + a = i1 + i2 := by
      have : 3 • a ∈ (H : Set Γ) := h3a_mem
      rw [hH_elems] at this
      have h3 : (3 : ℕ) • a = a + a + a := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
      rw [h3] at this; simpa using this
    let W := mkInteriorWheel (r := 3) (i := 1) (j := 1) (by omega) (by omega) (by omega) (by omega)
    let u : Fin 3 × Fin 3 := (⟨1, by omega⟩, ⟨1, by omega⟩)
    obtain ⟨k, hka, hkna, hkinv⟩ := h_wheel_opp W
    -- Helper to rule out 3•a = j for j ∈ {i1, i2} using corner between a and j
    have hkill_3a_inv : ∀ (j : Γ) (hj_inv : j + j = 0) (hj_ne_a : a ≠ j) (h3 : a + a + a = j)
        (k_j : Fin 4) (z : Fin 3 × Fin 3),
        f (W.v k_j) - f u = j → z ≠ u → GridAdj 3 (W.v k) z → GridAdj 3 (W.v k_j) z →
        ¬GridAdj 3 (W.v (k + 2)) z → False := by
      intro j hj_inv hj_ne_a h3 k_j z hfj hzu hkz hkjz hnopp
      set t1 := f z - f (W.v k) with ht1_def
      set t2 := f z - f (W.v k_j) with ht2_def
      have ht1 : t1 ∈ S := (hf.2.2 _ _).mp hkz
      have ht2 : t2 ∈ S := (hf.2.2 _ _).mp hkjz
      have hfz1 : f z - f u = a + t1 := by rw [ht1_def, ← hka]; abel
      have hrel : a + t1 = j + t2 := by
        have hfz2 : f z - f u = j + t2 := by rw [ht2_def, ← hfj]; abel
        rw [← hfz1, hfz2]
      have hnot_opp : a + t1 + a ∉ S := by
        intro hm; apply hnopp; rw [hf.2.2 (W.v (k + 2)) z]
        have : f z - f (W.v (k + 2)) = a + t1 + a := by
          calc f z - f (W.v (k + 2)) = (f z - f u) - (f (W.v (k + 2)) - f u) := by abel
            _ = (a + t1) - -a := by rw [hfz1, hkna]
            _ = a + t1 + a := by abel
        rw [this]; exact hm
      -- Let j' be the other involution
      have hj_in : j ∈ ({i1, i2} : Finset Γ) := by
        have : j ∈ S := hfj ▸ (hf.2.2 u _).mp (W.adj_u k_j)
        rw [hS] at this; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · exact absurd rfl hj_ne_a
        · exfalso; apply ha2; have := congrArg Neg.neg hj_inv; simpa [neg_add] using this
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h6a : (a + a + a) + (a + a + a) = 0 := by rw [h3]; exact hj_inv
      rw [hS] at ht1 ht2; simp only [mem_insert, mem_singleton] at ht1 ht2
      have hcase_other_inv : ∀ j' : Γ, j' ∈ ({i1, i2} : Finset Γ) → j' + j' = 0 → j' ≠ j → a ≠ j' → a + j' = j + t2 → False := by
        intro j' hj'_in hj' hne' ha_j' hrel'
        have hnj' : -j' = j' := (eq_neg_iff_add_eq_zero.mpr hj').symm
        rcases ht2 with h2 | h2 | h2 | h2
        · rw [h2] at hrel'
          exact hne' (by
            calc j' = (a + j') - a := by abel
              _ = (j + a) - a := by rw [hrel']
              _ = j := by abel)
        · rw [h2] at hrel'
          exact ha_j' (by
            calc a = (a + a + a) - a - a := by abel
              _ = (j + -a) - a := by rw [h3]; abel
              _ = (a + j') - a := by rw [← hrel']
              _ = j' := by abel)
        · rw [h2] at hrel'
          by_cases hji1 : j = i1
          · rw [hji1, hi1] at hrel'
            exact ha_j' (by
              calc a = (a + j') - j' := by abel
                _ = -j' := by rw [hrel', zero_sub]
                _ = j' := hnj')
          · have hji2 : j = i2 := by
              simp only [mem_insert, mem_singleton] at hj_in
              exact hj_in.resolve_left hji1
            have hj'i1 : j' = i1 := by
              simp only [mem_insert, mem_singleton] at hj'_in
              exact hj'_in.resolve_right (hji2 ▸ hne')
            rw [hj'i1, hji2] at hrel'
            exact ha_i2 (add_right_cancel hrel')
        · rw [h2] at hrel'
          by_cases hji2 : j = i2
          · rw [hji2, hi2] at hrel'
            exact ha_j' (by
              calc a = (a + j') - j' := by abel
                _ = -j' := by rw [hrel', zero_sub]
                _ = j' := hnj')
          · have hji1 : j = i1 := by
              simp only [mem_insert, mem_singleton] at hj_in
              exact hj_in.resolve_right hji2
            have hj'i2 : j' = i2 := by
              simp only [mem_insert, mem_singleton] at hj'_in
              exact hj'_in.resolve_left (hji1 ▸ hne')
            rw [hj'i2, hji1] at hrel'
            exact ha_i1 (add_right_cancel hrel')
      rcases ht1 with h1 | h1 | h1 | h1
      · apply hnot_opp; rw [h1, h3]
        simp only [mem_insert, mem_singleton] at hj_in; rcases hj_in with rfl | rfl <;> simp [hS]
      · apply hzu; apply hf.2.1; apply sub_eq_zero.mp; rw [hfz1, h1, add_neg_cancel]
      · by_cases hji1 : j = i1
        · apply hnot_opp; rw [h1, ← hji1]
          have : a + j + a = -a := by
            rw [← h3]; calc a + (a + a + a) + a = ((a + a + a) + (a + a + a)) - a := by abel
              _ = -a := by rw [h6a, zero_sub]
          rw [this, hS]; simp
        · exact hcase_other_inv i1 (by simp) hi1 (Ne.symm hji1) ha_i1 (h1 ▸ hrel)
      · by_cases hji2 : j = i2
        · apply hnot_opp; rw [h1, ← hji2]
          have : a + j + a = -a := by
            rw [← h3]; calc a + (a + a + a) + a = ((a + a + a) + (a + a + a)) - a := by abel
              _ = -a := by rw [h6a, zero_sub]
          rw [this, hS]; simp
        · exact hcase_other_inv i2 (by simp) hi2 (Ne.symm hji2) ha_i2 (h1 ▸ hrel)
    rcases h3a_cases with h3a0 | h3a1 | h3a2 | h3a12
    · apply deg4_triangle_free (by omega) hf hS4 a (by rw [hS]; simp) (-a) (by rw [hS]; simp)
      have : a - -a = -a := by
        calc a - -a = (a + a + a) - a := by abel
          _ = -a := by rw [h3a0, zero_sub]
      rw [this, hS]; simp
    · rcases hkinv with ⟨h1, _⟩ | ⟨_, h3⟩
      · exact hkill_3a_inv i1 hi1 ha_i1 h3a1 (k + 1) (W.c k) h1 (W.c_ne_u k)
          (W.adj_c_left k) (W.adj_c_right k) (W.not_adj_c_opp1 k)
      · exact hkill_3a_inv i1 hi1 ha_i1 h3a1 (k + 3) (W.c (k + 3)) h3 (W.c_ne_u (k + 3))
          (by simpa [add_assoc] using W.adj_c_right (k + 3)) (W.adj_c_left (k + 3))
          (by simpa [add_assoc] using W.not_adj_c_opp2 (k + 3))
    · rcases hkinv with ⟨_, h3⟩ | ⟨h1, _⟩
      · exact hkill_3a_inv i2 hi2 ha_i2 h3a2 (k + 3) (W.c (k + 3)) h3 (W.c_ne_u (k + 3))
          (by simpa [add_assoc] using W.adj_c_right (k + 3)) (W.adj_c_left (k + 3))
          (by simpa [add_assoc] using W.not_adj_c_opp2 (k + 3))
      · exact hkill_3a_inv i2 hi2 ha_i2 h3a2 (k + 1) (W.c k) h1 (W.c_ne_u k)
          (W.adj_c_left k) (W.adj_c_right k) (W.not_adj_c_opp1 k)
    · -- 3•a = i1 + i2: corners forced to ±a + i_m, then opposite corners differ by -a ∈ S!
      have h6a : (a + a + a) + (a + a + a) = 0 := by
        rw [h3a12]; calc (i1 + i2) + (i1 + i2) = (i1 + i1) + (i2 + i2) := by abel
          _ = 0 := by rw [hi1, hi2, add_zero]
      have hcorner := fun {x y z : Fin 3 × Fin 3} {s j : Γ} hs hj hfx hfy hzu hxz hyz =>
        r3_one_pair_corner_forced hf hS ha2 hi1 hi2 hi12 ha_i1 ha_i2 hna_i1 hna_i2
          hi1_ne0 hi2_ne0 h3a12 (u := u) (x := x) (y := y) (z := z) (s := s) (j := j)
          hs hj hfx hfy hzu hxz hyz
      have hfinish : ∀ (c1 c2 : Fin 3 × Fin 3),
          f c1 - f u = a + i1 → f c2 - f u = -a + i2 → ¬GridAdj 3 c2 c1 → False := by
        intro c1 c2 hc1 hc2 hnadj
        apply hnadj; rw [hf.2.2 c2 c1]
        have hdiff : f c1 - f c2 = -a := by
          calc f c1 - f c2 = (f c1 - f u) - (f c2 - f u) := by abel
            _ = (a + i1) - (-a + i2) := by rw [hc1, hc2]
            _ = (a + a) + (i1 + -i2) := by abel
            _ = (a + a) + (i1 + i2) := by rw [hneg_i2]
            _ = (a + a) + (a + a + a) := by rw [← h3a12]
            _ = ((a + a + a) + (a + a + a)) - a := by abel
            _ = -a := by rw [h6a, zero_sub]
        rw [hdiff, hS]; simp
      rcases hkinv with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact hfinish (W.c k) (W.c (k + 2))
          (hcorner (Or.inl rfl) (Or.inl rfl) hka h1 (W.c_ne_u k) (W.adj_c_left k) (W.adj_c_right k))
          (hcorner (Or.inr rfl) (Or.inr rfl) hkna h3 (W.c_ne_u (k + 2)) (W.adj_c_left (k + 2))
            (by simpa [add_assoc] using W.adj_c_right (k + 2)))
          (W.not_adj_c_opp_c k)
      · exact hfinish (W.c (k + 3)) (W.c (k + 1))
          (hcorner (Or.inl rfl) (Or.inl rfl) hka h3 (W.c_ne_u (k + 3))
            (by simpa [add_assoc] using W.adj_c_right (k + 3)) (W.adj_c_left (k + 3)))
          (hcorner (Or.inr rfl) (Or.inr rfl) hkna h1 (W.c_ne_u (k + 1))
            (by simpa [add_assoc] using W.adj_c_right (k + 1)) (W.adj_c_left (k + 1)))
          (by simpa [add_assoc] using W.not_adj_c_opp_c (k + 3))

/-- Helper 1 for `no_deg4_two_pairs`: in a degree-4 host `S = {±a, ±b}` with `|Γ| < r*(r+2)`,
every `InteriorWheel` places opposite signs on opposite neighbors: `f(W.v (k+2)) - f u = -(f(W.v k) - f u)`. -/
private lemma two_pairs_wheel_opp {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (hlt : Fintype.card Γ < r * (r + 2))
    {a b : Γ} (hgen2 : AddSubgroup.closure ({a, b} : Set Γ) = ⊤)
    (hS : S = {a, -a, b, -b}) (hS4 : S.card = 4)
    (ha2 : a + a ≠ 0) (hb2 : b + b ≠ 0)
    {u : Fin r × Fin r} (W : InteriorWheel r u) :
    ∀ k : Fin 4, f (W.v (k + 2)) - f u = -(f (W.v k) - f u) := by
  have hna : a ≠ -a := by intro h; apply ha2; rw [← eq_neg_iff_add_eq_zero]; exact h
  have hSba : S = {b, -b, a, -a} := by rw [hS]; ext w; simp only [mem_insert, mem_singleton]; tauto
  have ⟨hsurj, hinj⟩ := wheel_diffs_bij hf hS4 W
  have hconsec_4 : ∀ (p q : Γ), S = {p, -p, q, -q} → p + p ≠ 0 →
      ∀ k : Fin 4,
        ((f (W.v k) - f u = p ∧ f (W.v (k + 1)) - f u = -p) ∨
         (f (W.v k) - f u = -p ∧ f (W.v (k + 1)) - f u = p)) →
        4 • p = 0 := by
    intro p q hSpq hp2 k hk
    have hpnq : p ≠ q := by
      intro h; rw [hSpq, h] at hS4
      have : ({q, -q, q, -q} : Finset Γ) = {q, -q} := by ext w; simp
      rw [this] at hS4; have := card_le_two (a := q) (b := -q); omega
    have hpn_nq : p ≠ -q := by
      intro h; rw [hSpq, h] at hS4
      have : ({-q, - -q, q, -q} : Finset Γ) = {q, -q} := by ext w; simp
      rw [this] at hS4; have := card_le_two (a := q) (b := -q); omega
    have hnp_q : -p ≠ q := fun h => hpn_nq (by simpa using congrArg Neg.neg h)
    have hnp_nq : -p ≠ -q := fun h => hpnq (neg_inj.mp h)
    have hoth : ∀ s ∈ ({q, -q} : Finset Γ),
        f (W.v (k + 2)) - f u = s ∨ f (W.v (k + 3)) - f u = s := by
      intro s hs
      obtain ⟨ks, hks⟩ := hsurj s (by rw [hSpq]; simp only [mem_insert, mem_singleton] at hs ⊢; tauto)
      have hks0 : ks ≠ k := by
        intro h; rw [h] at hks; simp only [mem_insert, mem_singleton] at hs
        rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hs with rfl | rfl <;>
          first | exact hpnq (h1.symm.trans hks) | exact hpn_nq (h1.symm.trans hks)
                | exact hnp_q (h1.symm.trans hks) | exact hnp_nq (h1.symm.trans hks)
      have hks1 : ks ≠ k + 1 := by
        intro h; rw [h] at hks; simp only [mem_insert, mem_singleton] at hs
        rcases hk with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hs with rfl | rfl <;>
          first | exact hpnq (h2.symm.trans hks) | exact hpn_nq (h2.symm.trans hks)
                | exact hnp_q (h2.symm.trans hks) | exact hnp_nq (h2.symm.trans hks)
      have h23 : ks = k + 2 ∨ ks = k + 3 := by fin_cases k <;> fin_cases ks <;> simp_all
      rcases h23 with rfl | rfl; exact Or.inl hks; exact Or.inr hks
    let z := W.c k
    have hnot_q : ∀ s ∈ ({q, -q} : Finset Γ), (f z - f u) - s ∉ S := by
      intro s hs hmem
      rcases hoth s hs with h2 | h3
      · apply W.not_adj_c_opp1 k; rw [hf.2.2 (W.v (k + 2)) z]
        have : f z - f (W.v (k + 2)) = (f z - f u) - s := by rw [← h2]; abel
        rw [this]; exact hmem
      · apply W.not_adj_c_opp2 k; rw [hf.2.2 (W.v (k + 3)) z]
        have : f z - f (W.v (k + 3)) = (f z - f u) - s := by rw [← h3]; abel
        rw [this]; exact hmem
    have hcore : ∀ x y : Fin r × Fin r,
        f x - f u = p → f y - f u = -p → GridAdj r x z → GridAdj r y z → 4 • p = 0 := by
      intro x y hfx hfy hxz hyz
      set t1 := f z - f x with ht1_def
      set t2 := f z - f y with ht2_def
      have ht1 : t1 ∈ S := (hf.2.2 x z).mp hxz
      have ht2 : t2 ∈ S := (hf.2.2 y z).mp hyz
      have hfz1 : f z - f u = p + t1 := by rw [ht1_def, ← hfx]; abel
      have hrel : p + t1 = -p + t2 := by
        have hfz2 : f z - f u = -p + t2 := by rw [ht2_def, ← hfy]; abel
        rw [← hfz1, hfz2]
      rw [hSpq] at ht1 ht2; simp only [mem_insert, mem_singleton] at ht1 ht2
      rcases ht1 with h1 | h1 | h1 | h1
      · rw [h1] at hfz1 hrel
        rcases ht2 with h2 | h2 | h2 | h2
        · rw [h2, neg_add_cancel] at hrel; exact absurd hrel hp2
        · rw [h2] at hrel
          have h4 : (p + p) + (p + p) = 0 := by
            calc (p + p) + (p + p) = (-p + -p) + (p + p) := by rw [hrel]
              _ = 0 := by abel
          simpa [show (4 : ℕ) • p = (p + p) + (p + p) by
            rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, two_nsmul]] using h4
        · exfalso; apply hnot_q q (by simp); rw [hfz1]; rw [h2] at hrel
          have : p + p - q = -p := by rw [hrel]; abel
          rw [this, hSpq]; simp
        · exfalso; apply hnot_q (-q) (by simp); rw [hfz1]; rw [h2] at hrel
          have : p + p - -q = -p := by rw [hrel]; abel
          rw [this, hSpq]; simp
      · exfalso; apply W.c_ne_u k; apply hf.2.1; exact sub_eq_zero.mp (by rw [hfz1, h1, add_neg_cancel])
      · exfalso; apply hnot_q q (by simp); rw [hfz1, h1, add_sub_cancel_right, hSpq]; simp
      · exfalso; apply hnot_q (-q) (by simp); rw [hfz1, h1, add_sub_cancel_right, hSpq]; simp
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcore (W.v k) (W.v (k + 1)) h1 h2 (W.adj_c_left k) (W.adj_c_right k)
    · exact hcore (W.v (k + 1)) (W.v k) h2 h1 (W.adj_c_right k) (W.adj_c_left k)
  obtain ⟨ka, hka⟩ := hsurj a (by rw [hS]; simp)
  obtain ⟨kna, hkna⟩ := hsurj (-a) (by rw [hS]; simp)
  have hkne : ka ≠ kna := fun h => hna (hka.symm.trans (h ▸ hkna))
  have hno_consec : ∀ m : Fin 4,
      ((f (W.v m) - f u = a ∧ f (W.v (m + 1)) - f u = -a) ∨
       (f (W.v m) - f u = -a ∧ f (W.v (m + 1)) - f u = a)) → False := by
    intro m hm
    have h4a : 4 • a = 0 := hconsec_4 a b hS ha2 m hm
    have hmb : (f (W.v (m + 2)) - f u = b ∧ f (W.v (m + 3)) - f u = -b) ∨
               (f (W.v (m + 2)) - f u = -b ∧ f (W.v (m + 3)) - f u = b) := by
      have hmem2 : f (W.v (m + 2)) - f u ∈ S := (hf.2.2 u _).mp (W.adj_u (m + 2))
      have hmem3 : f (W.v (m + 3)) - f u ∈ S := (hf.2.2 u _).mp (W.adj_u (m + 3))
      have h23 : f (W.v (m + 2)) - f u ≠ f (W.v (m + 3)) - f u := fun h => by
        have := hinj h; fin_cases m <;> simp at this
      have h2m : f (W.v (m + 2)) - f u ≠ f (W.v m) - f u := fun h => by
        have := hinj h; fin_cases m <;> simp at this
      have h2m1 : f (W.v (m + 2)) - f u ≠ f (W.v (m + 1)) - f u := fun h => by
        have := hinj h; fin_cases m <;> simp at this
      have h3m : f (W.v (m + 3)) - f u ≠ f (W.v m) - f u := fun h => by
        have := hinj h; fin_cases m <;> simp at this
      have h3m1 : f (W.v (m + 3)) - f u ≠ f (W.v (m + 1)) - f u := fun h => by
        have := hinj h; fin_cases m <;> simp at this
      rw [hS] at hmem2 hmem3; simp only [mem_insert, mem_singleton] at hmem2 hmem3
      rcases hm with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      · rcases hmem2 with c2 | c2 | c2 | c2 <;> rcases hmem3 with c3 | c3 | c3 | c3 <;>
          first | exact Or.inl ⟨c2, c3⟩ | exact Or.inr ⟨c2, c3⟩
                | exact absurd (c2.trans h0.symm) h2m | exact absurd (c2.trans h1.symm) h2m1
                | exact absurd (c3.trans h0.symm) h3m | exact absurd (c3.trans h1.symm) h3m1
                | exact absurd (c2.trans c3.symm) h23
    have hstep : (m + 2) + 1 = m + 3 := by fin_cases m <;> rfl
    have h4b : 4 • b = 0 := hconsec_4 b a hSba hb2 (m + 2) (hstep ▸ hmb)
    exact not_dvd_16_of_grid_range hr (card_host_gt_sq hr hf) hlt
      (card_dvd_of_gen2 (m := 4) (n := 4) (by omega) (by omega) h4a h4b hgen2)
  have hka_opp : kna = ka + 2 := by
    rcases wheel_index_trichotomy ka kna hkne with h | h | h
    · exact h
    · exfalso; exact hno_consec ka (Or.inl ⟨hka, h ▸ hkna⟩)
    · exfalso; exact hno_consec kna (Or.inr ⟨hkna, h ▸ hka⟩)
  have hoth_opp : f (W.v (ka + 3)) - f u = -(f (W.v (ka + 1)) - f u) := by
    have hmem1 : f (W.v (ka + 1)) - f u ∈ S := (hf.2.2 u _).mp (W.adj_u (ka + 1))
    have hmem3 : f (W.v (ka + 3)) - f u ∈ S := (hf.2.2 u _).mp (W.adj_u (ka + 3))
    have h13 : f (W.v (ka + 1)) - f u ≠ f (W.v (ka + 3)) - f u := fun h => by
      have := hinj h; fin_cases ka <;> simp at this
    have h10 : f (W.v (ka + 1)) - f u ≠ a := fun h => by
      have := hinj (h.trans hka.symm); fin_cases ka <;> simp at this
    have h12 : f (W.v (ka + 1)) - f u ≠ -a := fun h => by
      have := hinj (h.trans (hka_opp ▸ hkna).symm); fin_cases ka <;> simp at this
    have h30 : f (W.v (ka + 3)) - f u ≠ a := fun h => by
      have := hinj (h.trans hka.symm); fin_cases ka <;> simp at this
    have h32 : f (W.v (ka + 3)) - f u ≠ -a := fun h => by
      have := hinj (h.trans (hka_opp ▸ hkna).symm); fin_cases ka <;> simp at this
    rw [hS] at hmem1 hmem3; simp only [mem_insert, mem_singleton] at hmem1 hmem3
    rcases hmem1 with c1 | c1 | c1 | c1 <;> rcases hmem3 with c3 | c3 | c3 | c3 <;>
      first | exact absurd c1 h10 | exact absurd c1 h12 | exact absurd c3 h30
            | exact absurd c3 h32 | exact absurd (c1.trans c3.symm) h13
            | (rw [c1, c3]; exact (neg_neg _).symm) | (rw [c1, c3])
  intro k
  have hcases : k = ka ∨ k = ka + 1 ∨ k = ka + 2 ∨ k = ka + 3 := by
    fin_cases ka <;> fin_cases k <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [hka, ← hka_opp, hkna]
  · have hstep : ka + 1 + 2 = ka + 3 := by fin_cases ka <;> rfl
    rw [hstep]; exact hoth_opp
  · have hstep : ka + 2 + 2 = ka := by fin_cases ka <;> rfl
    rw [hstep, ← hka_opp, hkna, hka, neg_neg]
  · have hstep : ka + 3 + 2 = ka + 1 := by fin_cases ka <;> rfl
    rw [hstep, hoth_opp, neg_neg]

/-- Helper 2 for `no_deg4_two_pairs`: when `2a ≠ ±2b` and opposite neighbors carry opposite signs,
every corner of an `InteriorWheel` closes affinely. -/
private lemma two_pairs_wheel_corner {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {r : ℕ} {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    {a b : Γ} (hS : S = {a, -a, b, -b}) (hS4 : S.card = 4)
    (ha2 : a + a ≠ 0) (hb2 : b + b ≠ 0)
    (h2a_ne_2b : a + a ≠ b + b) (h2a_ne_n2b : a + a ≠ (-b) + (-b))
    {u : Fin r × Fin r} (W : InteriorWheel r u)
    (hwheel_opp : ∀ k : Fin 4, f (W.v (k + 2)) - f u = -(f (W.v k) - f u))
    (k : Fin 4) :
    f (W.c k) - f u = (f (W.v k) - f u) + (f (W.v (k + 1)) - f u) := by
  set s := f (W.v k) - f u with hs_def
  set t := f (W.v (k + 1)) - f u with ht_def
  have hsS : s ∈ S := (hf.2.2 u _).mp (W.adj_u k)
  have htS : t ∈ S := (hf.2.2 u _).mp (W.adj_u (k + 1))
  have hns : f (W.v (k + 2)) - f u = -s := hwheel_opp k
  have hnt : f (W.v (k + 3)) - f u = -t := by
    have hstep : (k + 1) + 2 = k + 3 := by fin_cases k <;> rfl
    rw [← hstep]; exact hwheel_opp (k + 1)
  have ⟨_, hinj⟩ := wheel_diffs_bij hf hS4 W
  have hst : s ≠ t := fun h => by have := hinj h; fin_cases k <;> simp at this
  have hsnt : s ≠ -t := fun h => by
    have := hinj (h.trans hnt.symm); fin_cases k <;> simp at this
  have hs2 : s + s ≠ 0 := by
    rw [hS] at hsS; simp only [mem_insert, mem_singleton] at hsS
    rcases hsS with hs | hs | hs | hs <;> rw [hs]
    · exact ha2
    · intro h; apply ha2; have := congrArg Neg.neg h; simpa [neg_add] using this
    · exact hb2
    · intro h; apply hb2; have := congrArg Neg.neg h; simpa [neg_add] using this
  have h2s_ne_2t : s + s ≠ t + t := by
    rw [hS] at hsS htS; simp only [mem_insert, mem_singleton] at hsS htS
    rcases hsS with hs | hs | hs | hs <;> rcases htS with ht | ht | ht | ht
    · exact absurd (hs.trans ht.symm) hst
    · exact absurd (by rw [hs, ht, neg_neg] : s = -t) hsnt
    · rw [hs, ht]; exact h2a_ne_2b
    · rw [hs, ht]; exact h2a_ne_n2b
    · exact absurd (by rw [hs, ht] : s = -t) hsnt
    · exact absurd (hs.trans ht.symm) hst
    · rw [hs, ht]; intro h; apply h2a_ne_n2b; have := congrArg Neg.neg h; simpa [neg_add] using this
    · rw [hs, ht]; intro h; apply h2a_ne_2b; have := congrArg Neg.neg h; simpa [neg_add] using this
    · rw [hs, ht]; exact h2a_ne_2b.symm
    · rw [hs, ht]; intro h; apply h2a_ne_n2b; have := congrArg Neg.neg h; simpa [neg_add] using this.symm
    · exact absurd (hs.trans ht.symm) hst
    · exact absurd (by rw [hs, ht, neg_neg] : s = -t) hsnt
    · rw [hs, ht]; exact h2a_ne_n2b.symm
    · rw [hs, ht]; intro h; apply h2a_ne_2b; have := congrArg Neg.neg h; simpa [neg_add] using this.symm
    · exact absurd (by rw [hs, ht] : s = -t) hsnt
    · exact absurd (hs.trans ht.symm) hst
  have hSst : S = {s, -s, t, -t} := by
    have hne_s : s ≠ -s := by intro h; apply hs2; rw [← eq_neg_iff_add_eq_zero]; exact h
    have hns_t : -s ≠ t := fun h => hsnt (by simpa using congrArg Neg.neg h)
    have hns_nt : -s ≠ -t := fun h => hst (neg_inj.mp h)
    have ht_nt : t ≠ -t := fun h => by
      have := hinj (h.trans hnt.symm); fin_cases k <;> simp at this
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hsS
      · exact hf.1.2 s hsS
      · exact htS
      · exact hf.1.2 t htS
    · simp [hS4, hne_s, hst, hsnt, hns_t, hns_nt, ht_nt]
  set t1 := f (W.c k) - f (W.v k) with ht1_def
  set t2 := f (W.c k) - f (W.v (k + 1)) with ht2_def
  have ht1 : t1 ∈ S := (hf.2.2 _ _).mp (W.adj_c_left k)
  have ht2 : t2 ∈ S := (hf.2.2 _ _).mp (W.adj_c_right k)
  have hfz1 : f (W.c k) - f u = s + t1 := by rw [ht1_def, hs_def]; abel
  have hrel : s + t1 = t + t2 := by
    have hfz2 : f (W.c k) - f u = t + t2 := by rw [ht2_def, ht_def]; abel
    rw [← hfz1, hfz2]
  have hnot_ns : (s + t1) + s ∉ S := by
    intro hm; apply W.not_adj_c_opp1 k; rw [hf.2.2 (W.v (k + 2)) (W.c k)]
    have : f (W.c k) - f (W.v (k + 2)) = (s + t1) + s := by
      calc f (W.c k) - f (W.v (k + 2)) = (f (W.c k) - f u) - (f (W.v (k + 2)) - f u) := by abel
        _ = (s + t1) - -s := by rw [hfz1, hns]
        _ = (s + t1) + s := by abel
    rw [this]; exact hm
  have hnot_nt : (s + t1) + t ∉ S := by
    intro hm; apply W.not_adj_c_opp2 k; rw [hf.2.2 (W.v (k + 3)) (W.c k)]
    have : f (W.c k) - f (W.v (k + 3)) = (s + t1) + t := by
      calc f (W.c k) - f (W.v (k + 3)) = (f (W.c k) - f u) - (f (W.v (k + 3)) - f u) := by abel
        _ = (s + t1) - -t := by rw [hfz1, hnt]
        _ = (s + t1) + t := by abel
    rw [this]; exact hm
  rw [hSst] at ht1 ht2; simp only [mem_insert, mem_singleton] at ht1 ht2
  rw [hfz1]
  rcases ht1 with h1 | h1 | h1 | h1
  · rw [h1] at hrel hnot_ns; exfalso
    rcases ht2 with h2 | h2 | h2 | h2
    · rw [h2] at hrel; exact hst (add_right_cancel hrel)
    · rw [h2] at hrel; apply hnot_ns
      have : s + s + s = t := by
        calc s + s + s = (s + s) + s := rfl
          _ = (t + -s) + s := by rw [hrel]
          _ = t := by abel
      rw [this]; exact htS
    · rw [h2] at hrel; exact h2s_ne_2t hrel
    · rw [h2, add_neg_cancel] at hrel; exact hs2 hrel
  · exfalso; apply W.c_ne_u k; apply hf.2.1; exact sub_eq_zero.mp (by rw [hfz1, h1, add_neg_cancel])
  · rw [h1]
  · exfalso; apply hnot_nt; rw [h1]
    have : s + -t + t = s := by abel
    rw [this]; exact hsS

/-- Helper 3 for `no_deg4_two_pairs`: local wheel opposite-sign and corner-parallelogram
identities propagate to a global affine map `f(i, j) = f(0, 0) + i • h + j • v` with
`S = {h, -h, v, -v}`. -/
private lemma affine_of_wheel_opp_corner {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f) (hS4 : S.card = 4)
    (hwheel_opp : ∀ {u : Fin r × Fin r} (W : InteriorWheel r u) (k : Fin 4),
      f (W.v (k + 2)) - f u = -(f (W.v k) - f u))
    (hwheel_corner : ∀ {u : Fin r × Fin r} (W : InteriorWheel r u) (k : Fin 4),
      f (W.c k) - f u = (f (W.v k) - f u) + (f (W.v (k + 1)) - f u)) :
    let h := f (⟨1, by omega⟩, ⟨0, by omega⟩) - f (⟨0, by omega⟩, ⟨0, by omega⟩)
    let v := f (⟨0, by omega⟩, ⟨1, by omega⟩) - f (⟨0, by omega⟩, ⟨0, by omega⟩)
    S = {h, -h, v, -v} ∧
      ∀ u : Fin r × Fin r, f u = f (⟨0, by omega⟩, ⟨0, by omega⟩) + u.1.val • h + u.2.val • v := by
  -- Step 5: Every 1×1 grid square satisfies the parallelogram identity!
  have hpara : ∀ (i j : ℕ) (hi : i + 1 < r) (hj : j + 1 < r),
      f (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f (⟨i + 1, hi⟩, ⟨j, by omega⟩) =
      f (⟨i, by omega⟩, ⟨j + 1, hj⟩) - f (⟨i, by omega⟩, ⟨j, by omega⟩) := by
    intro i j hi hj
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0
        let W := mkInteriorWheel (r := r) (i := 1) (j := 1) (by omega) (by omega) (by omega) (by omega)
        have hc := hwheel_corner W 3
        have h31 : (3 : Fin 4) + 1 = 0 := rfl
        rw [h31] at hc
        simp only [W, mkInteriorWheel, Matrix.cons_val_zero, Matrix.cons_val,
          Nat.sub_self] at hc
        calc f (⟨1, hi⟩, ⟨1, hj⟩) - f (⟨1, hi⟩, ⟨0, by omega⟩)
            = (f (⟨0, by omega⟩, ⟨1, hj⟩) - f (⟨0, by omega⟩, ⟨0, by omega⟩)) +
              ((f (⟨0, by omega⟩, ⟨0, by omega⟩) - f (⟨1, hi⟩, ⟨1, hj⟩)) -
               ((f (⟨1, hi⟩, ⟨0, by omega⟩) - f (⟨1, hi⟩, ⟨1, hj⟩)) +
                (f (⟨0, by omega⟩, ⟨1, hj⟩) - f (⟨1, hi⟩, ⟨1, hj⟩)))) := by abel
          _ = f (⟨0, by omega⟩, ⟨1, hj⟩) - f (⟨0, by omega⟩, ⟨0, by omega⟩) := by
              rw [hc, sub_self, add_zero]
      · let W := mkInteriorWheel (r := r) (i := 1) (j := j) (by omega) (by omega) (by omega) hj
        have hc := hwheel_corner W 0
        have h01 : (0 : Fin 4) + 1 = 1 := rfl
        rw [h01] at hc
        simp only [W, mkInteriorWheel, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self] at hc
        calc f (⟨1, hi⟩, ⟨j + 1, hj⟩) - f (⟨1, hi⟩, ⟨j, by omega⟩)
            = (f (⟨0, by omega⟩, ⟨j + 1, hj⟩) - f (⟨1, hi⟩, ⟨j, by omega⟩)) -
              (f (⟨0, by omega⟩, ⟨j, by omega⟩) - f (⟨1, hi⟩, ⟨j, by omega⟩)) := by
              rw [hc]; abel
          _ = f (⟨0, by omega⟩, ⟨j + 1, hj⟩) - f (⟨0, by omega⟩, ⟨j, by omega⟩) := by abel
    · by_cases hj0 : j = 0
      · subst hj0
        let W := mkInteriorWheel (r := r) (i := i) (j := 1) (by omega) hi (by omega) (by omega)
        have hc := hwheel_corner W 2
        have h21 : (2 : Fin 4) + 1 = 3 := rfl
        rw [h21] at hc
        simp only [W, mkInteriorWheel, Matrix.cons_val, Nat.sub_self] at hc
        calc f (⟨i + 1, hi⟩, ⟨1, hj⟩) - f (⟨i + 1, hi⟩, ⟨0, by omega⟩)
            = (f (⟨i + 1, hi⟩, ⟨1, hj⟩) - f (⟨i, by omega⟩, ⟨1, hj⟩)) -
              (f (⟨i + 1, hi⟩, ⟨0, by omega⟩) - f (⟨i, by omega⟩, ⟨1, hj⟩)) := by abel
          _ = -(f (⟨i, by omega⟩, ⟨0, by omega⟩) - f (⟨i, by omega⟩, ⟨1, hj⟩)) := by
              rw [hc]; abel
          _ = f (⟨i, by omega⟩, ⟨1, hj⟩) - f (⟨i, by omega⟩, ⟨0, by omega⟩) := by abel
      · let W := mkInteriorWheel (r := r) (i := i) (j := j) (by omega) hi (by omega) hj
        have hc := hwheel_corner W 1
        have h11 : (1 : Fin 4) + 1 = 2 := rfl
        rw [h11] at hc
        simp only [W, mkInteriorWheel, Matrix.cons_val_one, Matrix.cons_val] at hc
        calc f (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f (⟨i + 1, hi⟩, ⟨j, by omega⟩)
            = (f (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f (⟨i, by omega⟩, ⟨j, by omega⟩)) -
              (f (⟨i + 1, hi⟩, ⟨j, by omega⟩) - f (⟨i, by omega⟩, ⟨j, by omega⟩)) := by abel
          _ = f (⟨i, by omega⟩, ⟨j + 1, hj⟩) - f (⟨i, by omega⟩, ⟨j, by omega⟩) := by
              rw [hc]; abel
  let h : Γ := f (⟨1, by omega⟩, ⟨0, by omega⟩) - f (⟨0, by omega⟩, ⟨0, by omega⟩)
  let v : Γ := f (⟨0, by omega⟩, ⟨1, by omega⟩) - f (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hrow_const : ∀ (i j : ℕ) (hi : i < r) (hj : j + 1 < r),
      f (⟨i, hi⟩, ⟨j + 1, hj⟩) - f (⟨i, hi⟩, ⟨j, by omega⟩) =
      f (⟨0, by omega⟩, ⟨j + 1, hj⟩) - f (⟨0, by omega⟩, ⟨j, by omega⟩) := by
    intro i j hi hj
    induction i with
    | zero => rfl
    | succ i ih => exact (hpara i j hi hj).trans (ih (by omega))
  have hcol_const : ∀ (i j : ℕ) (hi : i + 1 < r) (hj : j < r),
      f (⟨i + 1, hi⟩, ⟨j, hj⟩) - f (⟨i, by omega⟩, ⟨j, hj⟩) =
      f (⟨i + 1, hi⟩, ⟨0, by omega⟩) - f (⟨i, by omega⟩, ⟨0, by omega⟩) := by
    intro i j hi hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hp := hpara i j hi hj
      have hswap : f (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f (⟨i, by omega⟩, ⟨j + 1, hj⟩) =
          f (⟨i + 1, hi⟩, ⟨j, by omega⟩) - f (⟨i, by omega⟩, ⟨j, by omega⟩) := by
        calc f (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f (⟨i, by omega⟩, ⟨j + 1, hj⟩)
            = (f (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f (⟨i + 1, hi⟩, ⟨j, by omega⟩)) +
              (f (⟨i + 1, hi⟩, ⟨j, by omega⟩) - f (⟨i, by omega⟩, ⟨j + 1, hj⟩)) := by abel
          _ = (f (⟨i, by omega⟩, ⟨j + 1, hj⟩) - f (⟨i, by omega⟩, ⟨j, by omega⟩)) +
              (f (⟨i + 1, hi⟩, ⟨j, by omega⟩) - f (⟨i, by omega⟩, ⟨j + 1, hj⟩)) := by rw [hp]
          _ = f (⟨i + 1, hi⟩, ⟨j, by omega⟩) - f (⟨i, by omega⟩, ⟨j, by omega⟩) := by abel
      exact hswap.trans (ih (by omega))
  have hstep_v : ∀ (i j : ℕ) (hi : i < r) (hj : j + 1 < r),
      f (⟨i, hi⟩, ⟨j + 1, hj⟩) - f (⟨i, hi⟩, ⟨j, by omega⟩) = v := by
    intro i j hi hj
    rw [hrow_const i j hi hj]
    induction j with
    | zero => rfl
    | succ j ih =>
      let W := mkInteriorWheel (r := r) (i := 1) (j := j + 1) (by omega) (by omega) (by omega) hj
      have hopp := hwheel_opp W 1
      have h12 : (1 : Fin 4) + 2 = 3 := rfl
      rw [h12] at hopp
      simp only [W, mkInteriorWheel, Matrix.cons_val_one, Matrix.cons_val, Nat.add_sub_cancel] at hopp
      have heq1 : f (⟨1, by omega⟩, ⟨j + 2, hj⟩) - f (⟨1, by omega⟩, ⟨j + 1, by omega⟩) =
          f (⟨1, by omega⟩, ⟨j + 1, by omega⟩) - f (⟨1, by omega⟩, ⟨j, by omega⟩) := by
        have h1 := congrArg Neg.neg hopp
        simp only [neg_neg] at h1
        calc f (⟨1, by omega⟩, ⟨j + 2, hj⟩) - f (⟨1, by omega⟩, ⟨j + 1, by omega⟩)
            = -(f (⟨1, by omega⟩, ⟨j, by omega⟩) - f (⟨1, by omega⟩, ⟨j + 1, by omega⟩)) := h1.symm
          _ = f (⟨1, by omega⟩, ⟨j + 1, by omega⟩) - f (⟨1, by omega⟩, ⟨j, by omega⟩) := by abel
      rw [← hrow_const 1 (j + 1) (by omega) hj, heq1, hrow_const 1 j (by omega) (by omega)]
      exact ih (by omega)
  have hstep_h : ∀ (i j : ℕ) (hi : i + 1 < r) (hj : j < r),
      f (⟨i + 1, hi⟩, ⟨j, hj⟩) - f (⟨i, by omega⟩, ⟨j, hj⟩) = h := by
    intro i j hi hj
    rw [hcol_const i j hi hj]
    induction i with
    | zero => rfl
    | succ i ih =>
      let W := mkInteriorWheel (r := r) (i := i + 1) (j := 1) (by omega) hi (by omega) (by omega)
      have hopp := hwheel_opp W 0
      have h02 : (0 : Fin 4) + 2 = 2 := rfl
      rw [h02] at hopp
      simp only [W, mkInteriorWheel, Matrix.cons_val_zero, Matrix.cons_val, Nat.add_sub_cancel] at hopp
      have heq1 : f (⟨i + 2, hi⟩, ⟨1, by omega⟩) - f (⟨i + 1, by omega⟩, ⟨1, by omega⟩) =
          f (⟨i + 1, by omega⟩, ⟨1, by omega⟩) - f (⟨i, by omega⟩, ⟨1, by omega⟩) := by
        calc f (⟨i + 2, hi⟩, ⟨1, by omega⟩) - f (⟨i + 1, by omega⟩, ⟨1, by omega⟩)
            = -(f (⟨i, by omega⟩, ⟨1, by omega⟩) - f (⟨i + 1, by omega⟩, ⟨1, by omega⟩)) := hopp
          _ = f (⟨i + 1, by omega⟩, ⟨1, by omega⟩) - f (⟨i, by omega⟩, ⟨1, by omega⟩) := by abel
      rw [← hcol_const (i + 1) 1 hi (by omega), heq1, hcol_const i 1 (by omega) (by omega)]
      exact ih (by omega)
  have hS_hv : S = {h, -h, v, -v} := by
    have hint := interior_diffs_eq_S hf hS4 (i := 1) (j := 1) (by omega) (by omega) (by omega) (by omega)
    have hN : f (⟨0, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = -h := by
      rw [← hstep_h 0 1 (by omega) (by omega)]; abel
    have hS' : f (⟨2, by omega⟩, ⟨1, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = h :=
      hstep_h 1 1 (by omega) (by omega)
    have hW : f (⟨1, by omega⟩, ⟨0, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = -v := by
      rw [← hstep_v 1 0 (by omega) (by omega)]; abel
    have hE : f (⟨1, by omega⟩, ⟨2, by omega⟩) - f (⟨1, by omega⟩, ⟨1, by omega⟩) = v :=
      hstep_v 1 1 (by omega) (by omega)
    rw [← hint.1, hN, hS', hW, hE]
    ext w; simp only [mem_insert, mem_singleton]; tauto
  refine ⟨hS_hv, ?_⟩
  intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  induction i with
  | zero =>
    induction j with
    | zero => simp
    | succ j ihj =>
      have hs := hstep_v 0 j hi hj
      have hrec := ihj (by omega)
      calc f (⟨0, hi⟩, ⟨j + 1, hj⟩)
          = f (⟨0, hi⟩, ⟨j, by omega⟩) + (f (⟨0, hi⟩, ⟨j + 1, hj⟩) - f (⟨0, hi⟩, ⟨j, by omega⟩)) := by abel
        _ = (f (⟨0, by omega⟩, ⟨0, by omega⟩) + (0 : ℕ) • h + j • v) + v := by rw [hs, hrec]
        _ = f (⟨0, by omega⟩, ⟨0, by omega⟩) + (0 : ℕ) • h + (j + 1) • v := by
            rw [succ_nsmul]; abel
  | succ i ihi =>
    have hs := hstep_h i j hi hj
    have hrec := ihi (by omega)
    calc f (⟨i + 1, hi⟩, ⟨j, hj⟩)
        = f (⟨i, by omega⟩, ⟨j, hj⟩) + (f (⟨i + 1, hi⟩, ⟨j, hj⟩) - f (⟨i, by omega⟩, ⟨j, hj⟩)) := by abel
      _ = (f (⟨0, by omega⟩, ⟨0, by omega⟩) + i • h + j • v) + h := by rw [hs, hrec]
      _ = f (⟨0, by omega⟩, ⟨0, by omega⟩) + (i + 1) • h + j • v := by
          rw [succ_nsmul]; abel

/-- Elimination of degree-4 hosts with two non-involution inverse pairs `S = {±a, ±b}`
for all `r ≥ 3` and `|Γ| < r * (r + 2)`: proves global affine rigidity and applies
`affine_lower_bound`. -/
lemma no_deg4_two_pairs {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (hlt : Fintype.card Γ < r * (r + 2))
    (hgen : AddSubgroup.closure (S : Set Γ) = ⊤)
    {a b : Γ} (hS : S = {a, -a, b, -b})
    (ha2 : a + a ≠ 0) (hb2 : b + b ≠ 0) (hba : b ≠ a) (hbna : b ≠ -a) :
    False := by
  have hna : a ≠ -a := by intro h; apply ha2; rw [← eq_neg_iff_add_eq_zero]; exact h
  have hnb : b ≠ -b := by intro h; apply hb2; rw [← eq_neg_iff_add_eq_zero]; exact h
  have hab : a ≠ b := hba.symm
  have hanb : a ≠ -b := fun h => hbna (by simpa using congrArg Neg.neg h.symm)
  have hnab : -a ≠ b := hbna.symm
  have hnanb : -a ≠ -b := fun h => hab (neg_inj.mp h)
  have hS4 : S.card = 4 := by simp [hS, hna, hab, hanb, hnab, hnanb, hnb]
  have hgen2 : AddSubgroup.closure ({a, b} : Set Γ) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ AddSubgroup.closure (S : Set Γ) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction (p := fun y _ => y ∈ AddSubgroup.closure ({a, b} : Set Γ))
      ?_ (AddSubgroup.zero_mem _) (fun _ _ _ _ => AddSubgroup.add_mem _) (fun _ _ => AddSubgroup.neg_mem _) hx
    intro s hs; rw [hS] at hs; simp only [mem_coe, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (by simp))
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (by simp))
  have hno_2eq : ∀ p q : Γ, S = {p, -p, q, -q} → p ≠ q → p + p = q + q → False := by
    intro p q hSpq hpq h2eq
    let W := mkInteriorWheel (r := r) (i := 1) (j := 1) (by omega) (by omega) (by omega) (by omega)
    have ⟨hsurj, _⟩ := wheel_diffs_bij hf hS4 W
    obtain ⟨kp, hkp⟩ := hsurj p (by rw [hSpq]; simp)
    obtain ⟨kq, hkq⟩ := hsurj q (by rw [hSpq]; simp)
    have hkne : kp ≠ kq := fun h => hpq (hkp.symm.trans (h ▸ hkq))
    have hshift : ∀ x : Γ, x ∈ S ↔ x + (p - q) ∈ S := by
      have hdir : ∀ x : Γ, x ∈ S → x + (p - q) ∈ S := by
        intro x hx; rw [hSpq] at hx ⊢; simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with hx | hx | hx | hx <;> rw [hx]
        · right; right; left
          calc p + (p - q) = (p + p) - q := by abel
            _ = (q + q) - q := by rw [h2eq]
            _ = q := by abel
        · right; right; right; abel
        · left; abel
        · right; left
          calc -q + (p - q) = p - (q + q) := by abel
            _ = p - (p + p) := by rw [← h2eq]
            _ = -p := by abel
      have hinv : (p - q) + (p - q) = 0 := by
        calc (p - q) + (p - q) = (p + p) - (q + q) := by abel
          _ = 0 := sub_eq_zero.mpr h2eq
      intro x
      exact ⟨hdir x, fun hx => by
        have := hdir (x + (p - q)) hx
        simpa [add_assoc, hinv] using this⟩
    apply wheel_no_open_twins W hkne
    intro w
    rw [hf.2.2 (W.v kp) w, hf.2.2 (W.v kq) w, hshift (f w - f (W.v kp))]
    have hdiff : f w - f (W.v kp) + (p - q) = f w - f (W.v kq) := by
      rw [← hkp, ← hkq]; abel
    rw [hdiff]
  have h2a_ne_2b : a + a ≠ b + b := hno_2eq a b hS hab
  have h2a_ne_n2b : a + a ≠ (-b) + (-b) := by
    apply hno_2eq a (-b) _ hanb
    rw [hS]; ext x; simp only [mem_insert, mem_singleton, neg_neg]; tauto
  have hwheel_opp : ∀ {u : Fin r × Fin r} (W : InteriorWheel r u) (k : Fin 4),
      f (W.v (k + 2)) - f u = -(f (W.v k) - f u) := fun W =>
    two_pairs_wheel_opp hr hf hlt hgen2 hS hS4 ha2 hb2 W
  have hwheel_corner : ∀ {u : Fin r × Fin r} (W : InteriorWheel r u) (k : Fin 4),
      f (W.c k) - f u = (f (W.v k) - f u) + (f (W.v (k + 1)) - f u) := fun W =>
    two_pairs_wheel_corner hf hS hS4 ha2 hb2 h2a_ne_2b h2a_ne_n2b W (hwheel_opp W)
  obtain ⟨hS_hv, haff⟩ := affine_of_wheel_opp_corner hr hf hS4 hwheel_opp hwheel_corner
  have hge := affine_lower_bound hr hf hS_hv hgen haff
  omega

/-- Combined degree-4 lower bound: NO abelian group of order `< r * (r + 2)` admits a degree-4
induced embedding of `P_r □ P_r` for any `r ≥ 3`. -/
lemma no_deg4_below_bound {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {r : ℕ} (hr : 3 ≤ r) {S : Finset Γ} {f : Fin r × Fin r → Γ}
    (hf : IsInducedCayleyEmbedding r S f)
    (hS4 : S.card = 4)
    (hlt : Fintype.card Γ < r * (r + 2)) : False := by
  obtain ⟨K, _, S', f', hK_le, hS'_card, hgen, hf'⟩ := connected_reduction (by omega) hf
  have hK_lt : Fintype.card K < r * (r + 2) := lt_of_le_of_lt hK_le hlt
  have hS'4 : S'.card = 4 := by omega
  rcases classify_deg4_connection_set hf'.1 hS'4 with
    ⟨i1, i2, i3, i4, hS', h1, h2, h3, h4⟩ |
    ⟨a, i1, i2, hS', ha2, hi1, hi2, hi12, ha1, ha2', hna1, hna2⟩ |
    ⟨a, b, hS', ha2, hb2, hba, hbna⟩
  · exact no_deg4_four_involutions hr hf' hK_lt hgen hS' h1 h2 h3 h4
  · exact no_deg4_one_pair_two_involutions hr hf' hK_lt hgen hS' ha2 hi1 hi2 hi12 ha1 ha2' hna1 hna2
  · exact no_deg4_two_pairs hr hf' hK_lt hgen hS' ha2 hb2 hba hbna

/-! ## Section 6: Cyclic Structure of Order `2p` and Finite Exceptions -/

/-- Any finite abelian group of order `2 * p` (for an odd prime `p`) is isomorphic to `ZMod (2 * p)`. -/
lemma addCommGroup_equiv_zmod_of_two_mul_prime {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hcard : Fintype.card Γ = 2 * p) :
    Nonempty (Γ ≃+ ZMod (2 * p)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (2 * p) := ⟨by have := hp.out.ne_zero; omega⟩
  have hcardM : Fintype.card (Multiplicative Γ) = 2 * p := by
    rw [Fintype.card_congr Multiplicative.toAdd]; exact hcard
  obtain ⟨xM, hxM⟩ := exists_prime_orderOf_dvd_card (G := Multiplicative Γ) 2
    (by rw [hcardM]; exact dvd_mul_right 2 p)
  obtain ⟨yM, hyM⟩ := exists_prime_orderOf_dvd_card (G := Multiplicative Γ) p
    (by rw [hcardM]; exact dvd_mul_left p 2)
  let x : Γ := Multiplicative.toAdd xM
  let y : Γ := Multiplicative.toAdd yM
  have hx2 : 2 • x = 0 := by
    have hpow : xM ^ 2 = 1 := by rw [← hxM]; exact pow_orderOf_eq_one xM
    exact Multiplicative.ofAdd.injective (by simpa [x, ofAdd_nsmul] using hpow)
  have hyp : p • y = 0 := by
    have hpow : yM ^ p = 1 := by rw [← hyM]; exact pow_orderOf_eq_one yM
    exact Multiplicative.ofAdd.injective (by simpa [y, ofAdd_nsmul] using hpow)
  have h2pg : (2 * p) • (x + y) = 0 := by
    rw [smul_add]
    have h1 : (2 * p) • x = 0 := by rw [mul_comm, ← smul_smul, hx2, smul_zero]
    have h2 : (2 * p) • y = 0 := by rw [← smul_smul, hyp, smul_zero]
    rw [h1, h2, add_zero]
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).mpr hp2.symm
  have hdvd_ker : ∀ m : ℕ, m • (x + y) = 0 → 2 * p ∣ m := by
    intro m hm
    have hm_y : (2 * m) • y = 0 := by
      have h1 : (2 * m) • (x + y) = 0 := by rw [← smul_smul, hm, smul_zero]
      rw [smul_add, mul_comm 2 m, ← smul_smul m 2 x, hx2, smul_zero, zero_add, mul_comm m 2] at h1
      exact h1
    have hm_x : (p * m) • x = 0 := by
      have h1 : (p * m) • (x + y) = 0 := by rw [← smul_smul, hm, smul_zero]
      rw [smul_add, mul_comm p m, ← smul_smul m p y, hyp, smul_zero, add_zero, mul_comm m p] at h1
      exact h1
    have hpy : p ∣ 2 * m := by
      rw [← hyM, orderOf_dvd_iff_pow_eq_one]
      simpa [y, ofAdd_nsmul] using congrArg Multiplicative.ofAdd hm_y
    have h2x : 2 ∣ p * m := by
      rw [← hxM, orderOf_dvd_iff_pow_eq_one]
      simpa [x, ofAdd_nsmul] using congrArg Multiplicative.ofAdd hm_x
    have hpm : p ∣ m := hcop.symm.dvd_of_dvd_mul_left hpy
    have h2m : 2 ∣ m := hcop.dvd_of_dvd_mul_left h2x
    exact hcop.mul_dvd_of_dvd_of_dvd h2m hpm
  let φ : ZMod (2 * p) →+ Γ :=
    ZMod.lift (2 * p) ⟨zmultiplesAddHom Γ (x + y), by
      show ((2 * p : ℕ) : ℤ) • (x + y) = 0
      rw [natCast_zsmul]; exact h2pg⟩
  have hφ_nat : ∀ k : ℕ, φ (k : ZMod (2 * p)) = k • (x + y) := by
    intro k
    have : φ ((k : ℤ) : ZMod (2 * p)) = (k : ℤ) • (x + y) := by
      simpa [φ] using ZMod.lift_coe (n := 2 * p)
        ⟨zmultiplesAddHom Γ (x + y), by show ((2 * p : ℕ) : ℤ) • (x + y) = 0; rw [natCast_zsmul]; exact h2pg⟩ (k : ℤ)
    simpa [natCast_zsmul] using this
  have hinj : Function.Injective φ := by
    intro a b hab
    have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hval : ((a - b).val : ZMod (2 * p)) = a - b := ZMod.natCast_zmod_val (a - b)
    rw [← hval, hφ_nat] at h0
    have hdvd : 2 * p ∣ (a - b).val := hdvd_ker _ h0
    have hlt : (a - b).val < 2 * p := ZMod.val_lt (a - b)
    have hzero : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact sub_eq_zero.mp (by rw [← hval, hzero, Nat.cast_zero])
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-! ### Kernel-Verified Local Wheel Obstruction Checker for `ZMod N` -/

private def inListB (L : List ℕ) (x : ℕ) : Bool := L.any (· == x)

private def hasCornerNat (N : ℕ) (L : List ℕ) (x y o1 o2 : ℕ) : Bool :=
  L.any fun t =>
    let z := (x + t) % N
    z != 0 && !inListB L z &&
    inListB L ((z + N - y) % N) &&
    !inListB L ((z + N - o1) % N) &&
    !inListB L ((z + N - o2) % N)

private def wheelOkNat (N : ℕ) (L : List ℕ) (a b c d : ℕ) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d &&
  !inListB L ((a + N - b) % N) && !inListB L ((a + N - c) % N) &&
  !inListB L ((a + N - d) % N) && !inListB L ((b + N - c) % N) &&
  !inListB L ((b + N - d) % N) && !inListB L ((c + N - d) % N) &&
  hasCornerNat N L a b c d && hasCornerNat N L b c d a &&
  hasCornerNat N L c d a b && hasCornerNat N L d a b c

private def hasValidWheelNat (N : ℕ) (L : List ℕ) : Bool :=
  L.any fun a =>
    L.any fun b =>
      if a == b || inListB L ((a + N - b) % N) then false else
      L.any fun c =>
        if a == c || b == c || inListB L ((a + N - c) % N) || inListB L ((b + N - c) % N) then false else
        L.any fun d =>
          wheelOkNat N L a b c d

private lemma zmod_add_val {N : ℕ} [NeZero N] (x y : ZMod N) :
    (x + y).val = (x.val + y.val) % N := ZMod.val_add x y

private lemma zmod_sub_val {N : ℕ} [NeZero N] (x y : ZMod N) :
    (x - y).val = (x.val + N - y.val) % N := by
  have hN : 0 < N := NeZero.pos N
  have hy : y.val < N := ZMod.val_lt y
  have hcast : ((x.val + N - y.val : ℕ) : ZMod N) = x - y := by
    have hle : y.val ≤ x.val + N := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast]

private lemma inListB_iff_mem {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {L : List ℕ}
    (hL : ∀ x : ZMod N, x ∈ S ↔ inListB L x.val = true) (x : ZMod N) :
    x ∈ S ↔ x.val ∈ L := by
  rw [hL x, inListB, List.any_eq_true]
  constructor
  · rintro ⟨n, hn, hbeq⟩; exact (beq_iff_eq.mp hbeq) ▸ hn
  · intro hx; exact ⟨x.val, hx, beq_self_eq_true _⟩

/-- Soundness of `hasValidWheelNat`: every induced embedding of `P_r □ P_r` (`r ≥ 3`) into
`Cay(ZMod N, S)` satisfies `hasValidWheelNat N L = true` for any list `L` representing `S`. -/
private lemma hasValidWheelNat_of_embedding {N : ℕ} [NeZero N] {r : ℕ} (hr : 3 ≤ r)
    {S : Finset (ZMod N)} {f : Fin r × Fin r → ZMod N}
    (hf : IsInducedCayleyEmbedding r S f)
    {L : List ℕ} (hL : ∀ x : ZMod N, x ∈ S ↔ inListB L x.val = true) :
    hasValidWheelNat N L = true := by
  let W := mkInteriorWheel (r := r) (i := 1) (j := 1) (by omega) (by omega) (by omega) (by omega)
  let u : Fin r × Fin r := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let d : Fin 4 → ZMod N := fun k => f (W.v k) - f u
  have hd_mem : ∀ k : Fin 4, d k ∈ S := fun k => (hf.2.2 u (W.v k)).mp (W.adj_u k)
  have hd_L : ∀ k : Fin 4, (d k).val ∈ L := fun k => by
    have h := (hL (d k)).mp (hd_mem k)
    rw [inListB, List.any_eq_true] at h
    rcases h with ⟨n, hn, hbeq⟩
    exact (beq_iff_eq.mp hbeq) ▸ hn
  have hd_ne : ∀ k l : Fin 4, k ≠ l → (d k).val ≠ (d l).val := by
    intro k l hkl hv
    apply hkl; apply W.v_inj; apply hf.2.1
    have hdeq : d k = d l := by rw [← ZMod.natCast_zmod_val (d k), ← ZMod.natCast_zmod_val (d l), hv]
    exact sub_left_inj.mp hdeq
  have hd_indep : ∀ k l : Fin 4, inListB L (((d k).val + N - (d l).val) % N) = false := by
    intro k l
    rw [Bool.eq_false_iff]; intro hmem
    have hsub : d k - d l ∈ S := (hL (d k - d l)).mpr (by rw [zmod_sub_val]; exact hmem)
    have hdiff : f (W.v k) - f (W.v l) ∈ S := by
      have : f (W.v k) - f (W.v l) = d k - d l := by dsimp [d]; abel
      rw [this]; exact hsub
    exact W.not_adj_v_v l k ((hf.2.2 (W.v l) (W.v k)).mpr hdiff)
  have hnot_adj_cu : ∀ k : Fin 4, ¬GridAdj r u (W.c k) := by
    intro k h
    fin_cases k <;> (rw [gridAdj_iff] at h; simp [u, W, mkInteriorWheel, Fin.ext_iff] at h)
  have hcorner : ∀ k : Fin 4,
      hasCornerNat N L (d k).val (d (k + 1)).val (d (k + 2)).val (d (k + 3)).val = true := by
    intro k
    rw [hasCornerNat, List.any_eq_true]
    let t : ZMod N := f (W.c k) - f (W.v k)
    have htS : t ∈ S := (hf.2.2 (W.v k) (W.c k)).mp (W.adj_c_left k)
    have htL : t.val ∈ L := by
      have h := (hL t).mp htS; rw [inListB, List.any_eq_true] at h
      rcases h with ⟨n, hn, hbeq⟩; exact (beq_iff_eq.mp hbeq) ▸ hn
    refine ⟨t.val, htL, ?_⟩
    let z : ZMod N := f (W.c k) - f u
    have hz_eq : d k + t = z := by dsimp [d, t, z]; abel
    have hz_val : ((d k).val + t.val) % N = z.val := by rw [← zmod_add_val, hz_eq]
    have hz_ne0 : z.val ≠ 0 := by
      intro h0
      apply W.c_ne_u k; apply hf.2.1; apply sub_eq_zero.mp
      change z = 0
      rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero]
    have hz_notS : inListB L z.val = false := by
      rw [Bool.eq_false_iff]; intro hm
      exact hnot_adj_cu k ((hf.2.2 u (W.c k)).mpr ((hL z).mpr hm))
    have hz_adj1 : inListB L ((z.val + N - (d (k + 1)).val) % N) = true := by
      rw [← zmod_sub_val, ← hL]
      have : z - d (k + 1) = f (W.c k) - f (W.v (k + 1)) := by dsimp [z, d]; abel
      rw [this]; exact (hf.2.2 (W.v (k + 1)) (W.c k)).mp (W.adj_c_right k)
    have hz_not2 : inListB L ((z.val + N - (d (k + 2)).val) % N) = false := by
      rw [Bool.eq_false_iff]; intro hm
      apply W.not_adj_c_opp1 k; rw [hf.2.2 (W.v (k + 2)) (W.c k)]
      have : f (W.c k) - f (W.v (k + 2)) = z - d (k + 2) := by dsimp [z, d]; abel
      rw [this]; exact (hL _).mpr (by rw [zmod_sub_val]; exact hm)
    have hz_not3 : inListB L ((z.val + N - (d (k + 3)).val) % N) = false := by
      rw [Bool.eq_false_iff]; intro hm
      apply W.not_adj_c_opp2 k; rw [hf.2.2 (W.v (k + 3)) (W.c k)]
      have : f (W.c k) - f (W.v (k + 3)) = z - d (k + 3) := by dsimp [z, d]; abel
      rw [this]; exact (hL _).mpr (by rw [zmod_sub_val]; exact hm)
    simp only [hz_val, hz_notS, hz_adj1, hz_not2, hz_not3, Bool.not_false, Bool.and_true,
      bne_iff_ne, ne_eq]
    exact hz_ne0
  rw [hasValidWheelNat, List.any_eq_true]
  refine ⟨(d 0).val, hd_L 0, List.any_eq_true.mpr ⟨(d 1).val, hd_L 1, ?_⟩⟩
  have h01 : ((d 0).val == (d 1).val || inListB L (((d 0).val + N - (d 1).val) % N)) = false := by
    simp [hd_indep 0 1, hd_ne 0 1 (by decide)]
  simp only [h01, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
  refine ⟨(d 2).val, hd_L 2, ?_⟩
  have h012 : ((d 0).val == (d 2).val || (d 1).val == (d 2).val ||
      inListB L (((d 0).val + N - (d 2).val) % N) ||
      inListB L (((d 1).val + N - (d 2).val) % N)) = false := by
    simp [hd_indep 0 2, hd_indep 1 2, hd_ne 0 2 (by decide), hd_ne 1 2 (by decide)]
  simp only [h012, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
  refine ⟨(d 3).val, hd_L 3, ?_⟩
  have hc0 := hcorner 0
  have hc1 := hcorner 1
  have hc2 := hcorner 2
  have hc3 := hcorner 3
  simp only [wheelOkNat, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd_ne 0 1 (by decide), hd_ne 0 2 (by decide)⟩, hd_ne 0 3 (by decide)⟩,
    hd_ne 1 2 (by decide)⟩, hd_ne 1 3 (by decide)⟩, hd_ne 2 3 (by decide)⟩,
    hd_indep 0 1⟩, hd_indep 0 2⟩, hd_indep 0 3⟩, hd_indep 1 2⟩, hd_indep 1 3⟩, hd_indep 2 3⟩,
    hc0⟩, hc1⟩, hc2⟩, hc3⟩

private def hasTripleSum17 (a b : ℕ) : Bool :=
  let L4 := [a, 34 - a, b, 34 - b]
  L4.any fun x => L4.any fun y => L4.any fun z => (x + y + z) % 34 == 17

private theorem checkZ14d5_spec :
    ∀ a b : Fin 6, a < b →
      hasValidWheelNat 14 [7, a.val + 1, 14 - (a.val + 1), b.val + 1, 14 - (b.val + 1)] = false := by
  decide

private theorem checkZ14d6_spec :
    ∀ a b c : Fin 6, a < b → b < c →
      hasValidWheelNat 14
        [a.val + 1, 14 - (a.val + 1), b.val + 1, 14 - (b.val + 1), c.val + 1, 14 - (c.val + 1)] = false := by
  decide

private theorem checkZ34d5_spec :
    ∀ a b : Fin 16, a < b → hasTripleSum17 (a.val + 1) (b.val + 1) = true →
      hasValidWheelNat 34 [17, a.val + 1, 34 - (a.val + 1), b.val + 1, 34 - (b.val + 1)] = false := by
  decide

/-- Helper: every inverse-closed subset `S ⊆ ZMod (2 * m)` with `0 ∉ S` is uniquely determined
by whether `m ∈ S` and the subset `P = {x ∈ S | 1 ≤ x.val < m}`, with
`|S| = 2 * |P| + (if m ∈ S then 1 else 0)`. -/
private lemma zmod_even_connection_decomp {m : ℕ} (hm : 2 ≤ m) {S : Finset (ZMod (2 * m))}
    (hS : IsConnectionSet S) :
    let P : Finset (ZMod (2 * m)) := S.filter (fun x => 1 ≤ x.val ∧ x.val < m)
    haveI : NeZero (2 * m) := ⟨by omega⟩
    (S.card = 2 * P.card + if (m : ZMod (2 * m)) ∈ S then 1 else 0) ∧
    (∀ x : ZMod (2 * m), x ∈ S ↔
      ((x = (m : ZMod (2 * m)) ∧ (m : ZMod (2 * m)) ∈ S) ∨ x ∈ P ∨ -x ∈ P)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  intro P
  have hneg_val : ∀ x : ZMod (2 * m), x ≠ 0 → (-x).val = 2 * m - x.val := by
    intro x hx
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
    have hlt : x.val < 2 * m := ZMod.val_lt x
    have hcast : ((2 * m - x.val : ℕ) : ZMod (2 * m)) = -x := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hm_val : ((m : ZMod (2 * m))).val = m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hchar : ∀ x : ZMod (2 * m), x ∈ S ↔
      ((x = (m : ZMod (2 * m)) ∧ (m : ZMod (2 * m)) ∈ S) ∨ x ∈ P ∨ -x ∈ P) := by
    intro x
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h => hS.1 (h ▸ hx)
      have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
      have hxlt : x.val < 2 * m := ZMod.val_lt x
      by_cases h1 : x.val < m
      · right; left; exact mem_filter.mpr ⟨hx, by omega, h1⟩
      · by_cases h2 : x.val = m
        · left
          have hxm : x = (m : ZMod (2 * m)) := by rw [← ZMod.natCast_zmod_val x, h2]
          exact ⟨hxm, hxm ▸ hx⟩
        · right; right
          have hnv := hneg_val x hx0
          exact mem_filter.mpr ⟨hS.2 x hx, by omega, by omega⟩
    · rintro (⟨rfl, hmS⟩ | hxP | hnxP)
      · exact hmS
      · exact (mem_filter.mp hxP).1
      · have h := hS.2 (-x) (mem_filter.mp hnxP).1; rwa [neg_neg] at h
  refine ⟨?_, hchar⟩
  let Q : Finset (ZMod (2 * m)) := P.image Neg.neg
  have hQ_card : Q.card = P.card := card_image_of_injective P neg_injective
  have hPQ_disj : Disjoint P Q := by
    rw [disjoint_left]; intro x hxP hxQ
    rcases mem_image.mp hxQ with ⟨y, hyP, rfl⟩
    have hx1 := (mem_filter.mp hxP).2
    have hy1 := (mem_filter.mp hyP).2
    have hy0 : y ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hy1; omega
    have := hneg_val y hy0; omega
  by_cases hmS : (m : ZMod (2 * m)) ∈ S
  · have hS_eq : S = insert (m : ZMod (2 * m)) (P ∪ Q) := by
      ext x; rw [hchar x, mem_insert, mem_union, mem_image]
      simp only [hmS, and_true]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨-x, h, neg_neg x⟩)
      · rintro (h | h | ⟨y, hy, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by rwa [neg_neg]))
    have hm_not : (m : ZMod (2 * m)) ∉ P ∪ Q := by
      rw [mem_union]; rintro (hP | hQ)
      · have := (mem_filter.mp hP).2; rw [hm_val] at this; omega
      · rcases mem_image.mp hQ with ⟨y, hyP, hy_eq⟩
        have hy1 := (mem_filter.mp hyP).2
        have hy0 : y ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hy1; omega
        have := hneg_val y hy0
        have := congrArg ZMod.val hy_eq; rw [hm_val] at this; omega
    simp only [hmS, ↓reduceIte]
    rw [hS_eq, card_insert_of_notMem hm_not, card_union_of_disjoint hPQ_disj, hQ_card]; omega
  · have hS_eq : S = P ∪ Q := by
      ext x; rw [hchar x, mem_union, mem_image]
      simp only [hmS, and_false, false_or]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr ⟨-x, h, neg_neg x⟩
      · rintro (h | ⟨y, hy, rfl⟩); exact Or.inl h; exact Or.inr (by rwa [neg_neg])
    simp only [hmS, ↓reduceIte]
    rw [hS_eq, card_union_of_disjoint hPQ_disj, hQ_card]; omega

/-- Finite Exception 1: No finite abelian group of order 14 admits a degree-5 or degree-6
induced Cayley embedding of `P_3 □ P_3`. -/
lemma no_r3_N14_d56 {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {S : Finset Γ} {f : Fin 3 × Fin 3 → Γ}
    (hf : IsInducedCayleyEmbedding 3 S f)
    (hcard : Fintype.card Γ = 14) (hS : S.card = 5 ∨ S.card = 6) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨e⟩ := addCommGroup_equiv_zmod_of_two_mul_prime (Γ := Γ) 7 (by decide) hcard
  have hf' := isInducedCayleyEmbedding_equiv hf e
  set S' : Finset (ZMod 14) := S.map e.toEmbedding
  have hS'_card : S'.card = S.card := card_map _
  obtain ⟨hcard_eq, hchar⟩ := zmod_even_connection_decomp (m := 7) (by omega) hf'.1
  set P : Finset (ZMod 14) := S'.filter (fun x => 1 ≤ x.val ∧ x.val < 7)
  have h7eq : ((7 : ℕ) : ZMod (2 * 7)) = (7 : ZMod 14) := rfl
  simp only [h7eq] at hcard_eq hchar
  have hneg_val : ∀ a : ℕ, 1 ≤ a → a < 7 → (-(a : ZMod 14)).val = 14 - a := by
    intro a ha1 ha7
    have hcast : ((14 - a : ℕ) : ZMod 14) = -(a : ZMod 14) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rcases hS with hS5 | hS6
  · have hP2 : P.card = 2 ∧ (7 : ZMod 14) ∈ S' := by
      by_cases h7 : (7 : ZMod 14) ∈ S'
      · simp [h7] at hcard_eq; exact ⟨by omega, h7⟩
      · simp [h7] at hcard_eq; omega
    obtain ⟨x, y, hxy, hPeq⟩ := Finset.card_eq_two.mp hP2.1
    have hxP : x ∈ P := by rw [hPeq]; simp
    have hyP : y ∈ P := by rw [hPeq]; simp
    have hxv := (mem_filter.mp hxP).2
    have hyv := (mem_filter.mp hyP).2
    have hne_val : x.val ≠ y.val := fun h => hxy (by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h])
    wlog hlt : x.val < y.val generalizing x y
    · exact this y x hxy.symm (by rw [hPeq]; ext w; simp; tauto) hyP hxP hyv hxv hne_val.symm (by omega)
    let a := x.val; let b := y.val
    let L : List ℕ := [7, a, 14 - a, b, 14 - b]
    have hL : ∀ w : ZMod 14, w ∈ S' ↔ inListB L w.val = true := by
      intro w
      rw [hchar w, hPeq, show (7 : ZMod 14) ∈ S' ↔ True from iff_true_intro hP2.2, and_true]
      simp only [mem_insert, mem_singleton, inListB, L, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_true, beq_iff_eq]
      have h7v : (7 : ZMod 14).val = 7 := rfl
      have hx_eq : (a : ZMod 14) = x := ZMod.natCast_zmod_val x
      have hy_eq : (b : ZMod 14) = y := ZMod.natCast_zmod_val y
      have hnxv : (-x).val = 14 - a := by rw [← hx_eq]; exact hneg_val a hxv.1 hxv.2
      have hnyv : (-y).val = 14 - b := by rw [← hy_eq]; exact hneg_val b hyv.1 hyv.2
      have hval_inj : ∀ u v : ZMod 14, u = v ↔ u.val = v.val := fun u v =>
        ⟨congrArg ZMod.val, fun h => by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h]⟩
      rw [hval_inj w 7, hval_inj w x, hval_inj w y,
        show (-w = x ↔ w = -x) from ⟨fun h => by rw [← neg_neg w, h], fun h => by rw [h, neg_neg]⟩,
        show (-w = y ↔ w = -y) from ⟨fun h => by rw [← neg_neg w, h], fun h => by rw [h, neg_neg]⟩,
        hval_inj w (-x), hval_inj w (-y), h7v, hnxv, hnyv]
      tauto
    have hwheel := hasValidWheelNat_of_embedding (hr := le_refl 3) hf' hL
    have hspec := checkZ14d5_spec ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ (by show a - 1 < b - 1; omega)
    have ha1 : a - 1 + 1 = a := by omega
    have hb1 : b - 1 + 1 = b := by omega
    dsimp only at hspec
    rw [ha1, hb1] at hspec
    exact Bool.false_ne_true (hspec.symm.trans hwheel)
  · have hP3 : P.card = 3 ∧ (7 : ZMod 14) ∉ S' := by
      by_cases h7 : (7 : ZMod 14) ∈ S'
      · simp [h7] at hcard_eq; omega
      · simp [h7] at hcard_eq; exact ⟨by omega, h7⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, hPeq⟩ := Finset.card_eq_three.mp hP3.1
    have hxP : x ∈ P := by rw [hPeq]; simp
    have hyP : y ∈ P := by rw [hPeq]; simp
    have hzP : z ∈ P := by rw [hPeq]; simp
    have hval_ne : ∀ u v : ZMod 14, u ≠ v → u.val ≠ v.val := fun u v h hv =>
      h (by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, hv])
    have hsort : ∃ u v w : ZMod 14, P = {u, v, w} ∧ u.val < v.val ∧ v.val < w.val := by
      have h1 := hval_ne x y hxy; have h2 := hval_ne x z hxz; have h3 := hval_ne y z hyz
      rcases lt_or_gt_of_ne h1 with hxy' | hyx'
      · rcases lt_or_gt_of_ne h3 with hyz' | hzy'
        · exact ⟨x, y, z, hPeq, hxy', hyz'⟩
        · rcases lt_or_gt_of_ne h2 with hxz' | hzx'
          · exact ⟨x, z, y, by rw [hPeq]; ext q; simp; tauto, hxz', hzy'⟩
          · exact ⟨z, x, y, by rw [hPeq]; ext q; simp; tauto, hzx', hxy'⟩
      · rcases lt_or_gt_of_ne h2 with hxz' | hzx'
        · exact ⟨y, x, z, by rw [hPeq]; ext q; simp; tauto, hyx', hxz'⟩
        · rcases lt_or_gt_of_ne h3 with hyz' | hzy'
          · exact ⟨y, z, x, by rw [hPeq]; ext q; simp; tauto, hyz', hzx'⟩
          · exact ⟨z, y, x, by rw [hPeq]; ext q; simp; tauto, hzy', hyx'⟩
    obtain ⟨u, v, w, hPuvw, huv, hvw⟩ := hsort
    have huv' := (mem_filter.mp (by rw [hPuvw]; simp : u ∈ P)).2
    have hvv' := (mem_filter.mp (by rw [hPuvw]; simp : v ∈ P)).2
    have hwv' := (mem_filter.mp (by rw [hPuvw]; simp : w ∈ P)).2
    let a := u.val; let b := v.val; let c := w.val
    let L : List ℕ := [a, 14 - a, b, 14 - b, c, 14 - c]
    have hL : ∀ q : ZMod 14, q ∈ S' ↔ inListB L q.val = true := by
      intro q
      rw [hchar q, hPuvw, show (7 : ZMod 14) ∈ S' ↔ False from iff_false_intro hP3.2, and_false, false_or]
      simp only [mem_insert, mem_singleton, inListB, L, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_true, beq_iff_eq]
      have hu_eq : (a : ZMod 14) = u := ZMod.natCast_zmod_val u
      have hv_eq : (b : ZMod 14) = v := ZMod.natCast_zmod_val v
      have hw_eq : (c : ZMod 14) = w := ZMod.natCast_zmod_val w
      have hnuv : (-u).val = 14 - a := by rw [← hu_eq]; exact hneg_val a huv'.1 huv'.2
      have hnvv : (-v).val = 14 - b := by rw [← hv_eq]; exact hneg_val b hvv'.1 hvv'.2
      have hnwv : (-w).val = 14 - c := by rw [← hw_eq]; exact hneg_val c hwv'.1 hwv'.2
      have hval_inj : ∀ p q' : ZMod 14, p = q' ↔ p.val = q'.val := fun p q' =>
        ⟨congrArg ZMod.val, fun h => by rw [← ZMod.natCast_zmod_val p, ← ZMod.natCast_zmod_val q', h]⟩
      rw [hval_inj q u, hval_inj q v, hval_inj q w,
        show (-q = u ↔ q = -u) from ⟨fun h => by rw [← neg_neg q, h], fun h => by rw [h, neg_neg]⟩,
        show (-q = v ↔ q = -v) from ⟨fun h => by rw [← neg_neg q, h], fun h => by rw [h, neg_neg]⟩,
        show (-q = w ↔ q = -w) from ⟨fun h => by rw [← neg_neg q, h], fun h => by rw [h, neg_neg]⟩,
        hval_inj q (-u), hval_inj q (-v), hval_inj q (-w), hnuv, hnvv, hnwv]
      dsimp only [a, b, c]
      simp only [or_assoc]
      constructor
      · rintro (h | h | h | h | h | h) <;> simp [h]
      · rintro (h | h | h | h | h | h) <;> simp [h, eq_comm]
    have hwheel := hasValidWheelNat_of_embedding (hr := le_refl 3) hf' hL
    have hspec := checkZ14d6_spec ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
      (by show a - 1 < b - 1; omega) (by show b - 1 < c - 1; omega)
    have ha1 : a - 1 + 1 = a := by omega
    have hb1 : b - 1 + 1 = b := by omega
    have hc1 : c - 1 + 1 = c := by omega
    dsimp only at hspec
    rw [ha1, hb1, hc1] at hspec
    exact Bool.false_ne_true (hspec.symm.trans hwheel)

/-- Helper: if `U ⊆ ZMod 34` has size 25 and `W = univ \ U` contains no pair `{w, w + 17}`,
then `#{u ∈ U | u + 17 ∈ U} = 16`. -/
private lemma z34_in_U_pairs_card (U : Finset (ZMod 34)) (hU_card : U.card = 25)
    (hW_shift : ∀ w : ZMod 34, w ∉ U → w + 17 ∈ U) :
    (U.filter (fun u => u + 17 ∈ U)).card = 16 := by
  let W : Finset (ZMod 34) := Finset.univ \ U
  have hW_card : W.card = 9 := by
    rw [card_sdiff, inter_univ, card_univ, ZMod.card, hU_card]
  have h17_add : ∀ w : ZMod 34, w + 17 + 17 = w := by
    intro w; rw [add_assoc, show (17 : ZMod 34) + 17 = 0 by decide, add_zero]
  have hUW_card : (U.filter (fun u => u + 17 ∉ U)).card = 9 := by
    have hbi : U.filter (fun u => u + 17 ∉ U) = W.image (· + (17 : ZMod 34)) := by
      ext u; simp only [mem_filter, mem_image, W, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨_, huW⟩; exact ⟨u + 17, huW, h17_add u⟩
      · rintro ⟨w, hwW, rfl⟩; exact ⟨hW_shift w hwW, by rwa [h17_add]⟩
    rw [hbi, card_image_of_injective _ (add_left_injective 17), hW_card]
  have hsum := Finset.card_filter_add_card_filter_not (s := U) (p := fun u => u + 17 ∈ U)
  rw [hUW_card, hU_card] at hsum; omega

/-- Pure band-parity contradiction for `r = 5, Γ = ZMod 34, |S'| = 5, 17 ∈ S'`,
when `17` is not a sum of three elements of `S' \ {17}` (`10 ∣ 16`). -/
private lemma no_r5_N34_d5_band_parity {S' : Finset (ZMod 34)} {f' : Fin 5 × Fin 5 → ZMod 34}
    (hf' : IsInducedCayleyEmbedding 5 S' f')
    (hS'_card : S'.card = 5) (h17S : (17 : ZMod 34) ∈ S')
    (hno_trip : ∀ s1 s2 s3 : ZMod 34, s1 ∈ S' → s2 ∈ S' → s3 ∈ S' →
      s1 ≠ 17 → s2 ≠ 17 → s3 ≠ 17 → s1 + s2 + s3 ≠ 17) : False := by
  classical
  have htight : 2 * 5 ^ 2 * S'.card = Fintype.card (ZMod 34) * S'.card + 4 * 5 * (5 - 1) := by
    rw [hS'_card, ZMod.card]; norm_num
  have hW_indep := erdos_kelly_tight_indep (by omega) hf' htight
  set U : Finset (ZMod 34) := Finset.univ.image f'
  have hU_card : U.card = 25 := by rw [card_image_of_injective _ hf'.2.1]; simp
  have hUU_card : (U.filter (fun u => u + 17 ∈ U)).card = 16 := by
    refine z34_in_U_pairs_card U hU_card (fun w hw => ?_)
    by_contra hnotU
    exact hW_indep w (w + 17) hw hnotU (by simpa using h17S)
  let E17 : Finset ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)) :=
    Finset.univ.filter (fun p => GridAdj 5 p.1 p.2 ∧ f' p.2 - f' p.1 = 17)
  have hE17_card : E17.card = 16 := by
    have hbi : E17.image (fun p => f' p.1) = U.filter (fun u => u + 17 ∈ U) := by
      ext u; simp only [mem_image, mem_filter, mem_univ, true_and, E17]
      constructor
      · rintro ⟨⟨a1, a2⟩, ⟨_, hdiff⟩, rfl⟩
        refine ⟨mem_image.mpr ⟨a1, mem_univ _, rfl⟩, mem_image.mpr ⟨a2, mem_univ _, ?_⟩⟩
        rw [← hdiff]; abel
      · rintro ⟨huU, hu17U⟩
        rcases mem_image.mp huU with ⟨a1, _, rfl⟩
        rcases mem_image.mp hu17U with ⟨a2, _, ha2⟩
        have hdiff : f' a2 - f' a1 = 17 := by rw [ha2]; abel
        have hadj : GridAdj 5 a1 a2 := (hf'.2.2 a1 a2).mpr (by rw [hdiff]; exact h17S)
        exact ⟨(a1, a2), ⟨hadj, hdiff⟩, rfl⟩
    have hinj_E : Set.InjOn (fun p : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) => f' p.1) (E17 : Set _) := by
      intro p1 hp1 p2 hp2 hfeq
      simp only [mem_coe, E17, mem_filter, mem_univ, true_and] at hp1 hp2
      have h1 : p1.1 = p2.1 := hf'.2.1 hfeq
      have h2 : p1.2 = p2.2 := hf'.2.1 (by
        have ha : f' p1.2 = f' p1.1 + 17 := eq_add_of_sub_eq' hp1.2
        have hb : f' p2.2 = f' p2.1 + 17 := eq_add_of_sub_eq' hp2.2
        rw [ha, hb, h1])
      exact Prod.ext h1 h2
    rw [← hUU_card, ← hbi, card_image_of_injOn hinj_E]
  have hneg17 : -(17 : ZMod 34) = 17 := by decide
  have hsq_prop : ∀ (i j : ℕ) (hi : i + 1 < 5) (hj : j + 1 < 5),
      (f' (⟨i, by omega⟩, ⟨j + 1, hj⟩) - f' (⟨i, by omega⟩, ⟨j, by omega⟩) = 17 ↔
       f' (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f' (⟨i + 1, hi⟩, ⟨j, by omega⟩) = 17) ∧
      (f' (⟨i + 1, hi⟩, ⟨j, by omega⟩) - f' (⟨i, by omega⟩, ⟨j, by omega⟩) = 17 ↔
       f' (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) - f' (⟨i, by omega⟩, ⟨j + 1, hj⟩) = 17) := by
    intro i j hi hj
    let u00 : Fin 5 × Fin 5 := (⟨i, by omega⟩, ⟨j, by omega⟩)
    let u01 : Fin 5 × Fin 5 := (⟨i, by omega⟩, ⟨j + 1, hj⟩)
    let u10 : Fin 5 × Fin 5 := (⟨i + 1, hi⟩, ⟨j, by omega⟩)
    let u11 : Fin 5 × Fin 5 := (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
    set dT := f' u01 - f' u00
    set dB := f' u11 - f' u10
    set dL := f' u10 - f' u00
    set dR := f' u11 - f' u01
    have hdT : dT ∈ S' := (hf'.2.2 u00 u01).mp (gridAdj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have hdB : dB ∈ S' := (hf'.2.2 u10 u11).mp (gridAdj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have hdL : dL ∈ S' := (hf'.2.2 u00 u10).mp (gridAdj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hdR : dR ∈ S' := (hf'.2.2 u01 u11).mp (gridAdj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hno_adj : ∀ a1 a2 a3 : Fin 5 × Fin 5, a2 ≠ a3 →
        f' a2 - f' a1 = 17 → f' a3 - f' a1 = 17 → False := fun a1 a2 a3 hne h1 h2 =>
      hne (hf'.2.1 (by have := h1.trans h2.symm; exact sub_left_inj.mp this))
    have hno_adj' : ∀ a1 a2 a3 : Fin 5 × Fin 5, a1 ≠ a3 →
        f' a2 - f' a1 = 17 → f' a3 - f' a2 = 17 → False := fun a1 a2 a3 hne h1 h2 =>
      hne (hf'.2.1 (by
        have : f' a3 - f' a1 = 0 := by
          calc f' a3 - f' a1 = (f' a3 - f' a2) + (f' a2 - f' a1) := by abel
            _ = 17 + 17 := by rw [h2, h1]
            _ = 0 := by decide
        exact (sub_eq_zero.mp this).symm))
    have hTL : ¬(dT = 17 ∧ dL = 17) := fun ⟨h1, h2⟩ =>
      hno_adj u00 u01 u10 (by intro h; simp [u01, u10, Prod.ext_iff, Fin.ext_iff] at h) h1 h2
    have hTR : ¬(dT = 17 ∧ dR = 17) := fun ⟨h1, h2⟩ =>
      hno_adj' u00 u01 u11 (by intro h; simp [u00, u11, Prod.ext_iff, Fin.ext_iff] at h) h1 h2
    have hBL : ¬(dB = 17 ∧ dL = 17) := fun ⟨h1, h2⟩ =>
      hno_adj' u00 u10 u11 (by intro h; simp [u00, u11, Prod.ext_iff, Fin.ext_iff] at h) h2 h1
    have hBR : ¬(dB = 17 ∧ dR = 17) := fun ⟨h1, h2⟩ => by
      have h1' : f' u10 - f' u11 = 17 := by rw [← neg_sub]; change -dB = 17; rw [h1, hneg17]
      have h2' : f' u01 - f' u11 = 17 := by rw [← neg_sub]; change -dR = 17; rw [h2, hneg17]
      exact hno_adj u11 u10 u01 (by intro h; simp [u10, u01, Prod.ext_iff, Fin.ext_iff] at h) h1' h2'
    have hcycle : dT + dR - dB - dL = 0 := by dsimp [dT, dR, dB, dL]; abel
    constructor
    · constructor
      · intro hT; by_contra hB
        have hL : dL ≠ 17 := fun h => hTL ⟨hT, h⟩
        have hR : dR ≠ 17 := fun h => hTR ⟨hT, h⟩
        exact hno_trip (-dR) dB dL (hf'.1.2 _ hdR) hdB hdL
          (fun h => hR (by rw [← neg_neg dR, h, hneg17])) hB hL
          (by calc -dR + dB + dL = dT - (dT + dR - dB - dL) := by abel
                _ = 17 := by rw [hcycle, sub_zero, hT])
      · intro hB; by_contra hT
        have hL : dL ≠ 17 := fun h => hBL ⟨hB, h⟩
        have hR : dR ≠ 17 := fun h => hBR ⟨hB, h⟩
        exact hno_trip dT dR (-dL) hdT hdR (hf'.1.2 _ hdL)
          hT hR (fun h => hL (by rw [← neg_neg dL, h, hneg17]))
          (by calc dT + dR + -dL = dB + (dT + dR - dB - dL) := by abel
                _ = 17 := by rw [hcycle, add_zero, hB])
    · constructor
      · intro hL; by_contra hR
        have hT : dT ≠ 17 := fun h => hTL ⟨h, hL⟩
        have hB : dB ≠ 17 := fun h => hBL ⟨h, hL⟩
        exact hno_trip dT dR (-dB) hdT hdR (hf'.1.2 _ hdB)
          hT hR (fun h => hB (by rw [← neg_neg dB, h, hneg17]))
          (by calc dT + dR + -dB = dL + (dT + dR - dB - dL) := by abel
                _ = 17 := by rw [hcycle, add_zero, hL])
      · intro hR; by_contra hL
        have hT : dT ≠ 17 := fun h => hTR ⟨h, hR⟩
        have hB : dB ≠ 17 := fun h => hBR ⟨h, hR⟩
        exact hno_trip (-dT) dB dL (hf'.1.2 _ hdT) hdB hdL
          (fun h => hT (by rw [← neg_neg dT, h, hneg17])) hB hL
          (by calc -dT + dB + dL = dR - (dT + dR - dB - dL) := by abel
                _ = 17 := by rw [hcycle, sub_zero, hR])
  have hH_const : ∀ (i j : ℕ) (hi : i < 5) (hj : j + 1 < 5),
      f' (⟨i, hi⟩, ⟨j + 1, hj⟩) - f' (⟨i, hi⟩, ⟨j, by omega⟩) = 17 ↔
      f' (⟨0, by omega⟩, ⟨j + 1, hj⟩) - f' (⟨0, by omega⟩, ⟨j, by omega⟩) = 17 := by
    intro i j hi hj
    induction i with
    | zero => rfl
    | succ i ih => exact ((hsq_prop i j hi hj).1.symm).trans (ih (by omega))
  have hV_const : ∀ (i j : ℕ) (hi : i + 1 < 5) (hj : j < 5),
      f' (⟨i + 1, hi⟩, ⟨j, hj⟩) - f' (⟨i, by omega⟩, ⟨j, hj⟩) = 17 ↔
      f' (⟨i + 1, hi⟩, ⟨0, by omega⟩) - f' (⟨i, by omega⟩, ⟨0, by omega⟩) = 17 := by
    intro i j hi hj
    induction j with
    | zero => rfl
    | succ j ih => exact ((hsq_prop i j hi hj).2.symm).trans (ih (by omega))
  let Hset : Finset (Fin 4) := Finset.univ.filter fun j =>
    f' (⟨0, by omega⟩, ⟨j.val + 1, by omega⟩) - f' (⟨0, by omega⟩, ⟨j.val, by omega⟩) = 17
  let Vset : Finset (Fin 4) := Finset.univ.filter fun i =>
    f' (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩) - f' (⟨i.val, by omega⟩, ⟨0, by omega⟩) = 17
  let EE := (Finset.univ : Finset (Fin 5)) ×ˢ Hset
  let EW := (Finset.univ : Finset (Fin 5)) ×ˢ Hset
  let ES := Vset ×ˢ (Finset.univ : Finset (Fin 5))
  let EN := Vset ×ˢ (Finset.univ : Finset (Fin 5))
  let mE : Fin 5 × Fin 4 → (Fin 5 × Fin 5) × (Fin 5 × Fin 5) := fun ⟨i, j⟩ =>
    ((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩))
  let mW : Fin 5 × Fin 4 → (Fin 5 × Fin 5) × (Fin 5 × Fin 5) := fun ⟨i, j⟩ =>
    ((i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val, by omega⟩))
  let mS : Fin 4 × Fin 5 → (Fin 5 × Fin 5) × (Fin 5 × Fin 5) := fun ⟨i, j⟩ =>
    ((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j))
  let mN : Fin 4 × Fin 5 → (Fin 5 × Fin 5) × (Fin 5 × Fin 5) := fun ⟨i, j⟩ =>
    ((⟨i.val + 1, by omega⟩, j), (⟨i.val, by omega⟩, j))
  have hE_inj : Function.Injective mE := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    simp only [mE, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1.1 (Fin.ext h.1.2)
  have hW_inj : Function.Injective mW := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    simp only [mW, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1.1 (Fin.ext h.2.2)
  have hS_inj : Function.Injective mS := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    simp only [mS, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1.1) h.1.2
  have hN_inj : Function.Injective mN := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    simp only [mN, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext h.2.1) h.1.2
  have hE17_eq : E17 = (EE.image mE ∪ EW.image mW) ∪ (ES.image mS ∪ EN.image mN) := by
    ext ⟨u, v⟩
    simp only [E17, mem_filter, mem_univ, true_and, mem_union, mem_image, EE, EW, ES, EN,
      mem_product, Hset, Vset, and_true]
    constructor
    · rintro ⟨hadj, hdiff⟩
      rcases gridAdj_iff.mp hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
      · left; left
        refine ⟨(u.1, ⟨u.2.val, by omega⟩), ?_, ?_⟩
        · rw [← hH_const u.1.val u.2.val u.1.isLt (by omega)]
          have hu' : (⟨u.1.val, u.1.isLt⟩, ⟨u.2.val, by omega⟩) = u := by ext <;> rfl
          have hv' : (⟨u.1.val, u.1.isLt⟩, ⟨u.2.val + 1, by omega⟩) = v := by
            ext; exact congrArg Fin.val h1; exact h2.symm
          rw [hu', hv']; exact hdiff
        · ext <;> simp [mE, h1, h2]
      · left; right
        refine ⟨(u.1, ⟨v.2.val, by omega⟩), ?_, ?_⟩
        · rw [← hH_const u.1.val v.2.val u.1.isLt (by omega)]
          have hv' : (⟨u.1.val, u.1.isLt⟩, ⟨v.2.val, by omega⟩) = v := by
            ext; exact congrArg Fin.val h1; rfl
          have hu' : (⟨u.1.val, u.1.isLt⟩, ⟨v.2.val + 1, by omega⟩) = u := by
            ext; rfl; exact h2.symm
          rw [hu', hv', ← neg_sub, hdiff, hneg17]
        · ext <;> simp [mW, h1, h2]
      · right; left
        refine ⟨(⟨u.1.val, by omega⟩, u.2), ?_, ?_⟩
        · rw [← hV_const u.1.val u.2.val (by omega) u.2.isLt]
          have hu' : (⟨u.1.val, by omega⟩, ⟨u.2.val, u.2.isLt⟩) = u := by ext <;> rfl
          have hv' : (⟨u.1.val + 1, by omega⟩, ⟨u.2.val, u.2.isLt⟩) = v := by
            ext; exact h1.symm; exact congrArg Fin.val h2
          rw [hu', hv']; exact hdiff
        · ext <;> simp [mS, h1, h2]
      · right; right
        refine ⟨(⟨v.1.val, by omega⟩, u.2), ?_, ?_⟩
        · rw [← hV_const v.1.val u.2.val (by omega) u.2.isLt]
          have hv' : (⟨v.1.val, by omega⟩, ⟨u.2.val, u.2.isLt⟩) = v := by
            ext; rfl; exact congrArg Fin.val h2
          have hu' : (⟨v.1.val + 1, by omega⟩, ⟨u.2.val, u.2.isLt⟩) = u := by
            ext; exact h1.symm; rfl
          rw [hu', hv', ← neg_sub, hdiff, hneg17]
        · ext <;> simp [mN, h1, h2]
    · rintro ((⟨⟨i, j⟩, hjH, h⟩ | ⟨⟨i, j⟩, hjH, h⟩) |
              (⟨⟨i, j⟩, hiV, h⟩ | ⟨⟨i, j⟩, hiV, h⟩))
      · rcases Prod.mk.inj h with ⟨hu, hv⟩; rw [← hu, ← hv]
        exact ⟨gridAdj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩),
          (hH_const i.val j.val i.isLt (by omega)).mpr hjH⟩
      · rcases Prod.mk.inj h with ⟨hu, hv⟩; rw [← hu, ← hv]
        refine ⟨gridAdj_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩), ?_⟩
        have := (hH_const i.val j.val i.isLt (by omega)).mpr hjH
        rw [← neg_sub, this, hneg17]
      · rcases Prod.mk.inj h with ⟨hu, hv⟩; rw [← hu, ← hv]
        exact ⟨gridAdj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩),
          (hV_const i.val j.val (by omega) j.isLt).mpr hiV⟩
      · rcases Prod.mk.inj h with ⟨hu, hv⟩; rw [← hu, ← hv]
        refine ⟨gridAdj_iff.mpr (Or.inr ⟨rfl, Or.inr rfl⟩), ?_⟩
        have := (hV_const i.val j.val (by omega) j.isLt).mpr hiV
        rw [← neg_sub, this, hneg17]
  have hd1 : Disjoint (EE.image mE) (EW.image mW) := by
    rw [disjoint_left]; intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨⟨i1, j1⟩, _, rfl⟩
    rcases mem_image.mp hp2 with ⟨⟨i2, j2⟩, _, h⟩
    simp only [mE, mW, Prod.mk.injEq, Fin.mk.injEq] at h; omega
  have hd2 : Disjoint (ES.image mS) (EN.image mN) := by
    rw [disjoint_left]; intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨⟨i1, j1⟩, _, rfl⟩
    rcases mem_image.mp hp2 with ⟨⟨i2, j2⟩, _, h⟩
    simp only [mS, mN, Prod.mk.injEq, Fin.mk.injEq] at h; omega
  have hd12 : Disjoint (EE.image mE ∪ EW.image mW) (ES.image mS ∪ EN.image mN) := by
    rw [disjoint_left]; intro p hp1 hp2
    have h1 : p.1.1 = p.2.1 := by
      rcases mem_union.mp hp1 with h | h <;> rcases mem_image.mp h with ⟨⟨i, j⟩, _, rfl⟩ <;> rfl
    have h2 : p.1.1 ≠ p.2.1 := by
      rcases mem_union.mp hp2 with h | h <;> rcases mem_image.mp h with ⟨⟨i, j⟩, _, rfl⟩ <;>
        simp [mS, mN, Fin.ext_iff]
    exact h2 h1
  have hcard10 : E17.card = 10 * (Hset.card + Vset.card) := by
    rw [hE17_eq, card_union_of_disjoint hd12, card_union_of_disjoint hd1,
      card_union_of_disjoint hd2,
      card_image_of_injective _ hE_inj, card_image_of_injective _ hW_inj,
      card_image_of_injective _ hS_inj, card_image_of_injective _ hN_inj]
    simp [EE, EW, ES, EN, card_product]
    ring
  omega

/-- Finite Exception 2: No finite abelian group of order 34 admits a degree-5 induced Cayley
embedding of `P_5 □ P_5`.
- When `17 ∈ S4 + S4 + S4` (16 pairs): ruled out by kernel-verified local wheel check (`checkZ34d5_spec`).
- When `17 ∉ S4 + S4 + S4` (104 pairs): ruled out by `no_r5_N34_d5_band_parity` (`10 ∣ 16`). -/
lemma no_r5_N34_d5 {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {S : Finset Γ} {f : Fin 5 × Fin 5 → Γ}
    (hf : IsInducedCayleyEmbedding 5 S f)
    (hcard : Fintype.card Γ = 34) (hS5 : S.card = 5) : False := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨e⟩ := addCommGroup_equiv_zmod_of_two_mul_prime (Γ := Γ) 17 (by decide) hcard
  have hf' := isInducedCayleyEmbedding_equiv hf e
  set S' : Finset (ZMod 34) := S.map e.toEmbedding
  have hS'_card : S'.card = 5 := by rw [card_map, hS5]
  obtain ⟨hcard_eq, hchar⟩ := zmod_even_connection_decomp (m := 17) (by omega) hf'.1
  set P : Finset (ZMod 34) := S'.filter (fun x => 1 ≤ x.val ∧ x.val < 17)
  have h17eq : ((17 : ℕ) : ZMod (2 * 17)) = (17 : ZMod 34) := rfl
  simp only [h17eq] at hcard_eq hchar
  have hP2 : P.card = 2 ∧ (17 : ZMod 34) ∈ S' := by
    by_cases h17 : (17 : ZMod 34) ∈ S'
    · simp [h17] at hcard_eq; exact ⟨by omega, h17⟩
    · simp [h17] at hcard_eq; omega
  obtain ⟨x, y, hxy, hPeq⟩ := Finset.card_eq_two.mp hP2.1
  have hxP : x ∈ P := by rw [hPeq]; simp
  have hyP : y ∈ P := by rw [hPeq]; simp
  have hxv := (mem_filter.mp hxP).2
  have hyv := (mem_filter.mp hyP).2
  have hne_val : x.val ≠ y.val := fun h => hxy (by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h])
  wlog hlt : x.val < y.val generalizing x y
  · exact this y x hxy.symm (by rw [hPeq]; ext w; simp; tauto) hyP hxP hyv hxv hne_val.symm (by omega)
  let a := x.val; let b := y.val
  have hneg_val : ∀ n : ℕ, 1 ≤ n → n < 17 → (-(n : ZMod 34)).val = 34 - n := by
    intro n hn1 hn17
    have hcast : ((34 - n : ℕ) : ZMod 34) = -(n : ZMod 34) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let L : List ℕ := [17, a, 34 - a, b, 34 - b]
  have hL : ∀ w : ZMod 34, w ∈ S' ↔ inListB L w.val = true := by
    intro w
    rw [hchar w, hPeq, show (17 : ZMod 34) ∈ S' ↔ True from iff_true_intro hP2.2, and_true]
    simp only [mem_insert, mem_singleton, inListB, L, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq]
    have h17v : (17 : ZMod 34).val = 17 := rfl
    have hx_eq : (a : ZMod 34) = x := ZMod.natCast_zmod_val x
    have hy_eq : (b : ZMod 34) = y := ZMod.natCast_zmod_val y
    have hnxv : (-x).val = 34 - a := by rw [← hx_eq]; exact hneg_val a hxv.1 hxv.2
    have hnyv : (-y).val = 34 - b := by rw [← hy_eq]; exact hneg_val b hyv.1 hyv.2
    have hval_inj : ∀ u v : ZMod 34, u = v ↔ u.val = v.val := fun u v =>
      ⟨congrArg ZMod.val, fun h => by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h]⟩
    rw [hval_inj w 17, hval_inj w x, hval_inj w y,
      show (-w = x ↔ w = -x) from ⟨fun h => by rw [← neg_neg w, h], fun h => by rw [h, neg_neg]⟩,
      show (-w = y ↔ w = -y) from ⟨fun h => by rw [← neg_neg w, h], fun h => by rw [h, neg_neg]⟩,
      hval_inj w (-x), hval_inj w (-y), h17v, hnxv, hnyv]
    tauto
  by_cases htrip : hasTripleSum17 a b = true
  · have hwheel := hasValidWheelNat_of_embedding (hr := by omega) hf' hL
    have ha1 : a - 1 + 1 = a := by omega
    have hb1 : b - 1 + 1 = b := by omega
    have hspec := checkZ34d5_spec ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩
      (by show a - 1 < b - 1; omega) (by dsimp only; rw [ha1, hb1]; exact htrip)
    dsimp only at hspec
    rw [ha1, hb1] at hspec
    exact Bool.false_ne_true (hspec.symm.trans hwheel)
  · have hno_trip : ∀ s1 s2 s3 : ZMod 34, s1 ∈ S' → s2 ∈ S' → s3 ∈ S' →
        s1 ≠ 17 → s2 ≠ 17 → s3 ≠ 17 → s1 + s2 + s3 ≠ 17 := by
      intro s1 s2 s3 hs1 hs2 hs3 h1 h2 h3 hsum
      apply htrip
      rw [hasTripleSum17, List.any_eq_true]
      have hmemL4 : ∀ s : ZMod 34, s ∈ S' → s ≠ 17 → s.val ∈ [a, 34 - a, b, 34 - b] := by
        intro s hs h17
        have h := (hL s).mp hs
        simp only [inListB, L, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          beq_iff_eq] at h
        have h17v : s.val ≠ 17 := fun hv => h17 (by rw [← ZMod.natCast_zmod_val s, hv]; rfl)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        tauto
      refine ⟨s1.val, hmemL4 s1 hs1 h1, List.any_eq_true.mpr
        ⟨s2.val, hmemL4 s2 hs2 h2, List.any_eq_true.mpr
          ⟨s3.val, hmemL4 s3 hs3 h3, beq_iff_eq.mpr ?_⟩⟩⟩
      have hcast : (((s1.val + s2.val + s3.val) : ℕ) : ZMod 34) = 17 := by
        push_cast; simp only [ZMod.natCast_zmod_val]; exact hsum
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast] at hv
      exact hv
    exact no_r5_N34_d5_band_parity hf' hS'_card hP2.2 hno_trip

/-! ## Section 7: Main Theorem — Resolution of Problem 6 -/

/-- Universal lower bound: for every `r ≥ 3` and every `N < r * (r + 2)`, NO finite abelian
group of order `N` admits a Cayley graph containing `P_r □ P_r` as an induced subgraph. -/
theorem grid_lower_bound (r : ℕ) (hr : 3 ≤ r) (N : ℕ) (hN : N < r * (r + 2)) :
    ¬HasAbelianCayleyHost r N := by
  classical
  rintro ⟨Γ, _, _, hcard, S, f, hf⟩
  have hlt : Fintype.card Γ < r * (r + 2) := hcard ▸ hN
  rcases degree_classification hr hf hlt with
    hS4 | ⟨rfl, h34, h5⟩ | ⟨rfl, h14, h56⟩
  · exact no_deg4_below_bound hr hf hS4 hlt
  · exact no_r5_N34_d5 hf h34 h5
  · exact no_r3_N14_d56 hf h14 h56

/-- **Main Theorem (Fokam Souop–Bitjoka, Section 9, Problem 6)**:
For every integer `r ≥ 3`, the minimum order `η(P_r □ P_r)` of a finite abelian Cayley host
for the `r × r` grid graph `P_r □ P_r` is exactly `r * (r + 2)`:
1. (`HasAbelianCayleyHost r (r * (r + 2))`) `Cay(ZMod (r * (r + 2)), {±1, ±(r + 1)})`
   contains `P_r □ P_r` as an induced subgraph (Proposition 4.4 upper bound).
2. (`∀ N < r * (r + 2), ¬HasAbelianCayleyHost r N`) No finite abelian group of smaller order
   admits an induced Cayley embedding of `P_r □ P_r`. -/
theorem fokam_souop_bitjoka_grid_conjecture (r : ℕ) (hr : 3 ≤ r) :
    HasAbelianCayleyHost r (r * (r + 2)) ∧ ∀ N < r * (r + 2), ¬HasAbelianCayleyHost r N :=
  ⟨prop_4_4_upper_bound r hr, fun N hN => grid_lower_bound r hr N hN⟩

end GridConjecture

#print axioms GridConjecture.fokam_souop_bitjoka_grid_conjecture
