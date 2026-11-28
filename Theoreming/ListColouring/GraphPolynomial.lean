import Theoreming.ListColouring.Coefficient

/-!
# A graph-polynomial list-colouring theorem

Abstract setting: every vertex `v` lies in a `k`-element set `Q v`, any two distinct members
`w, w'` of a `Q v` satisfy `w ∈ Q w'` or `w' ∈ Q w`, and some colouring `c₀` with values in a
`k`-element set `B` is injective on every `Q v`. Then for all lists `S v` of size `k` there is
`s` with `s v ∈ S v` and `s v ≠ s w` whenever `w ∈ Q v`, `w ≠ v`.

The polynomial is `P = ∏_v ∏_{w ∈ Q v ∖ {v}} (x_v - x_w)`. By `TaoCA.coeff_eq_sum` with
`B_v = B`, its coefficient at `∏ x_v ^ (k - 1)` is the number of `c ∈ B^V` with `P(c) ≠ 0`,
which is positive (`c₀`), and the Combinatorial Nullstellensatz finishes
(`Theoreming.ListColouring.exists_eval_ne_zero`; Mathlib's
`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`).

Mathematics: the argument in the proof of Theorem 2.1 of R. Tao, arXiv:2611.20947 (2026), after
Alon–Tarsi; `isKChoosable_of_cover` packages it as a choosability statement.

Origin: koolkao/tao-circular-arc-lean (`lean/TaoCA/GraphPoly.lean`, v1.0.0, DOI
10.5281/zenodo.24628620), by Ming-Chih Kao; namespace changed, `isKChoosable_of_cover` added.
-/

open Finset MvPolynomial

namespace Theoreming.ListColouring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph polynomial `∏_v ∏_{w ∈ Q v ∖ {v}} (x_v - x_w)`. -/
noncomputable def graphPoly (Q : V → Finset V) : MvPolynomial V ℚ :=
  ∏ v, ∏ w ∈ (Q v).erase v, (X v - X w)

theorem eval_graphPoly (Q : V → Finset V) (c : V → ℚ) :
    eval c (graphPoly Q) = ∏ v, ∏ w ∈ (Q v).erase v, (c v - c w) := by
  simp [graphPoly, map_prod]

theorem eval_graphPoly_ne_zero_iff (Q : V → Finset V) (c : V → ℚ) :
    eval c (graphPoly Q) ≠ 0 ↔ ∀ v, ∀ w ∈ Q v, w ≠ v → c v ≠ c w := by
  rw [eval_graphPoly, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, Finset.prod_ne_zero_iff, Finset.mem_erase,
    ne_eq, sub_eq_zero]
  constructor
  · intro h v w hw hwv; exact h v w ⟨hwv, hw⟩
  · intro h v w hw; exact h v w hw.2 hw.1

theorem totalDegree_graphPoly (Q : V → Finset V) (k : ℕ) (hQc : ∀ v, (Q v).card = k)
    (hQv : ∀ v, v ∈ Q v) : (graphPoly Q).totalDegree ≤ Fintype.card V * (k - 1) := by
  unfold graphPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_univ.symm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ w ∈ (Q v).erase v, (X v - X w : MvPolynomial V ℚ).totalDegree
      ≤ ∑ _w ∈ (Q v).erase v, 1 := by
        refine Finset.sum_le_sum fun w _ => (totalDegree_sub _ _).trans ?_
        simp [totalDegree_X]
    _ = k - 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (hQv v), hQc v]

/-- If `P(c) ≠ 0` and the clique condition holds, `c` is injective on each `Q v`. -/
theorem injOn_of_eval_ne_zero (Q : V → Finset V)
    (hcl : ∀ v, ∀ w ∈ Q v, ∀ w' ∈ Q v, w ≠ w' → w ∈ Q w' ∨ w' ∈ Q w)
    (c : V → ℚ) (hc : eval c (graphPoly Q) ≠ 0) (v : V) : Set.InjOn c (Q v) := by
  rw [eval_graphPoly_ne_zero_iff] at hc
  intro w hw w' hw' hww'
  by_contra hne
  rcases hcl v w hw w' hw' hne with h | h
  · exact hc w' w h hne hww'.symm
  · exact hc w w' h (Ne.symm hne) hww'

omit [Fintype V] in
theorem prod_erase_eq (B : Finset ℚ) (k : ℕ) (hB : B.card = k) (Q : Finset V) (hQ : Q.card = k)
    (v : V) (hv : v ∈ Q) (c : V → ℚ) (hcB : ∀ w, c w ∈ B) (hinj : Set.InjOn c Q) :
    ∏ w ∈ Q.erase v, (c v - c w) = ∏ a ∈ B.erase (c v), (c v - a) := by
  have hinj' : Set.InjOn c (Q.erase v) := hinj.mono fun x hx => Finset.mem_of_mem_erase hx
  have himg' : (Q.erase v).image c = B.erase (c v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
      refine Finset.mem_erase.2 ⟨fun h => ?_, hcB w⟩
      exact (Finset.mem_erase.1 hw).1 (hinj (Finset.mem_of_mem_erase hw) hv h)
    · rw [Finset.card_image_of_injOn hinj', Finset.card_erase_of_mem hv,
        Finset.card_erase_of_mem (hcB v), hQ, hB]
  rw [← himg', Finset.prod_image]
  intro x hx y hy hxy
  exact hinj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy

theorem exists_eval_ne_zero (k : ℕ) (hk : 1 ≤ k) (Q : V → Finset V) (hQv : ∀ v, v ∈ Q v)
    (hQc : ∀ v, (Q v).card = k)
    (hcl : ∀ v, ∀ w ∈ Q v, ∀ w' ∈ Q v, w ≠ w' → w ∈ Q w' ∨ w' ∈ Q w)
    (B : Finset ℚ) (hB : B.card = k) (c₀ : V → ℚ) (hc₀B : ∀ v, c₀ v ∈ B)
    (hc₀ : ∀ v, Set.InjOn c₀ (Q v))
    (S : V → Finset ℚ) (hS : ∀ v, (S v).card = k) :
    ∃ s : V → ℚ, (∀ v, s v ∈ S v) ∧ ∀ v, ∀ w ∈ Q v, w ≠ v → s v ≠ s w := by
  set P := graphPoly Q
  have hdeg := totalDegree_graphPoly Q k hQc hQv
  have hcoeff := coeff_eq_sum k hk (fun _ => B) (fun _ => hB) P hdeg
  -- each term is `1` or `0`
  have hterm : ∀ c ∈ Fintype.piFinset fun _ : V => B,
      eval c P / ∏ v, ∏ a ∈ B.erase (c v), (c v - a) = if eval c P ≠ 0 then 1 else 0 := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    split_ifs with h
    · have : eval c P = ∏ v, ∏ a ∈ B.erase (c v), (c v - a) := by
        rw [eval_graphPoly]
        exact Finset.prod_congr rfl fun v _ =>
          prod_erase_eq B k hB (Q v) (hQc v) v (hQv v) c hc
            (injOn_of_eval_ne_zero Q hcl c h v)
      rw [← this, div_self h]
    · rw [not_not.1 h, zero_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole] at hcoeff
  have hc₀P : eval c₀ P ≠ 0 := by
    rw [eval_graphPoly_ne_zero_iff]
    intro v w hw hwv h
    exact hwv (hc₀ v hw (hQv v) h.symm)
  have hne : P.coeff (constExp V (k - 1)) ≠ 0 := by
    rw [hcoeff, Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨c₀, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hc₀B, hc₀P⟩⟩
  have hdeg' : P.totalDegree = (constExp V (k - 1)).degree := by
    rw [Finsupp.degree_eq_sum]
    simp only [constExp_apply, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    refine le_antisymm hdeg ?_
    have := le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    simpa using this
  obtain ⟨s, hsS, hs⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P
    (constExp V (k - 1)) hne hdeg' S (fun v => by rw [constExp_apply, hS]; omega)
  exact ⟨s, hsS, (eval_graphPoly_ne_zero_iff Q s).1 hs⟩

/-- `G` is `k`-choosable: every assignment of `k`-element lists `L v ⊆ ℕ` admits a proper colouring
with `C v ∈ L v` (Erdős–Rubin–Taylor). Adapted from `SimpleGraph.IsKChoosable` in
google-deepmind/formal-conjectures (Apache-2.0; see `NOTICE`). -/
def IsKChoosable {W : Type*} (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ L : W → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/-- **Choosability from a clique-like cover.** Let every vertex `v` lie in a `k`-element set `Q v`
such that two distinct members of a `Q v` always contain one another in their own sets, every edge
`uv` has `v ∈ Q u` or `u ∈ Q v`, and some `k`-colouring `c₀` is injective on every `Q v`. Then `G`
is `k`-choosable. -/
theorem isKChoosable_of_cover (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (Q : V → Finset V)
    (hQv : ∀ v, v ∈ Q v) (hQc : ∀ v, (Q v).card = k)
    (hcl : ∀ v, ∀ w ∈ Q v, ∀ w' ∈ Q v, w ≠ w' → w ∈ Q w' ∨ w' ∈ Q w)
    (hadj : ∀ u v, G.Adj u v → v ∈ Q u ∨ u ∈ Q v)
    (c₀ : V → Fin k) (hc₀ : ∀ v, Set.InjOn c₀ (Q v)) : IsKChoosable G k := by
  intro S hS
  set B : Finset ℚ := (range k).image (Nat.cast)
  have hB : B.card = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, card_range]
  let c : V → ℚ := fun v => ((c₀ v : ℕ) : ℚ)
  have hcB : ∀ v, c v ∈ B := fun v =>
    Finset.mem_image.2 ⟨c₀ v, Finset.mem_range.2 (c₀ v).isLt, rfl⟩
  have hc : ∀ v, Set.InjOn c (Q v) := by
    intro v w hw w' hw' h
    apply hc₀ v hw hw'
    have h' : ((c₀ w : ℕ) : ℚ) = ((c₀ w' : ℕ) : ℚ) := h
    exact Fin.ext (by exact_mod_cast h')
  obtain ⟨s, hsS, hs⟩ := exists_eval_ne_zero k hk Q hQv hQc hcl B hB c hcB hc
    (fun v => (S v).image Nat.cast)
    (fun v => by rw [Finset.card_image_of_injective _ Nat.cast_injective, hS])
  choose n hn hns using fun v => Finset.mem_image.1 (hsS v)
  refine ⟨SimpleGraph.Coloring.mk n ?_, hn⟩
  intro u v huv heq
  have hne : u ≠ v := G.ne_of_adj huv
  rcases hadj u v huv with h | h
  · exact hs u v h hne.symm (by rw [← hns u, ← hns v, heq])
  · exact hs v u h hne (by rw [← hns v, ← hns u, heq])

end Theoreming.ListColouring
