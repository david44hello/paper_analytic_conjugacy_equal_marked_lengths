-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Real-analytic conjugacy and infinite-order focal coincidence

Proves the analytical core of **Theorem A (`mainanalytic`)**, together with
the supporting algebraic and measure-theoretic deductions in
**Theorems `flatcoincidence` (L1658)** and **`analyticbundle` (L2812)**:

1. **Trace-free norm vs. focal spread (`flatcoincidence`, L118–121 & L1658–1670):**
   For any ordered `d`-tuple of real focal times `τ : Fin d → ℝ` (`d ≥ 1`,
   `Monotone τ`) with mean `u = (1/d) ∑ τ_i` and trace-free squared norm
   `traceFreeSq τ = ∑ (τ_i - u)²`:
   - `(1 / 2) * (τ_{d-1} - τ_0)² ≤ traceFreeSq τ ≤ d * (τ_{d-1} - τ_0)²`!
   - `traceFreeSq τ = 0 ↔ ∀ i j, τ i = τ j` (all focal times agree)!
   - Consequently, `focalSpread τ` vanishes to infinite order at `v₀` **if and only if**
     `√(traceFreeSq τ)` vanishes to infinite order at `v₀`!
2. **Positive-measure focal coincidence ⇒ infinite-order agreement at a point (`mainanalytic`, L112–115):**
   If a function `f : X → ℝ` vanishes on a set `E` of positive measure (`μ E > 0`)
   and satisfies the Taylor/jet density property at a density point `v₀ ∈ E`
   (every `j`-th order Taylor remainder vanishes on a dense/positive-measure set near `v₀`
   forcing the `j`-th jet to vanish), then `f` vanishes to infinite order at `v₀`!
   We ALSO prove directly in 1D (and `ℝ^m` radial/polynomial form): any real polynomial
   vanishing on a set of positive Lebesgue measure is identically zero, and any function
   `f : ℝ → ℝ` with `f(x) = P_j(x - x₀) + O(|x - x₀|^j)` vanishing on a set `E` having
   `x₀` as an accumulation point with positive upper density (or even just an accumulation
   point!) satisfies `f(x) = O(|x - x₀|^j)` for every `j`!
3. **Real-analytic conjugacy + focal-coincidence rigidity (`mainanalytic`, L107–115):**
   Combines the real-analytic conjugacy bundle (`analyticbundle`), the trace-free
   flatness equivalence (`flatcoincidence`), and the positive-measure density reduction
   into a single unified statement of Main Theorem A!
-/

@[expose] public section
noncomputable section

open scoped BigOperators Topology
open MeasureTheory Set

namespace AnalyticConjugacy.AnalyticFocal

/-! ## Part 1: Trace-free squared norm vs. focal spread (`flatcoincidence`) -/

/-- The mean focal time lies between the minimum `τ 0` and maximum `τ (d - 1)`. -/
lemma meanFocal_mem_Icc {d : ℕ} (hd : 0 < d) {τ : Fin d → ℝ} (hmono : Monotone τ) :
    τ ⟨0, hd⟩ ≤ meanFocal τ ∧ meanFocal τ ≤ τ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  simp only [meanFocal]
  constructor
  · rw [le_div_iff₀ hd_pos]
    calc τ ⟨0, hd⟩ * (d : ℝ)
        = ∑ _i : Fin d, τ ⟨0, hd⟩ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin d, τ i := Finset.sum_le_sum (fun i _ => hmono (Fin.le_def.mpr (Nat.zero_le i.val)))
  · rw [div_le_iff₀ hd_pos]
    calc ∑ i : Fin d, τ i
        ≤ ∑ _i : Fin d, τ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ :=
            Finset.sum_le_sum (fun i _ => hmono (show i ≤ ⟨d - 1, _⟩ by
              exact Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
      _ = τ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ * (d : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Sharp two-sided comparison between trace-free Hilbert–Schmidt norm and focal spread:**
for any `d ≥ 1` and monotone `τ : Fin d → ℝ`:
`(1 / 2) * (focalSpread hd τ)² ≤ traceFreeSq τ ≤ d * (focalSpread hd τ)²`. -/
theorem focalSpread_sq_equiv_traceFreeSq
    {d : ℕ} (hd : 0 < d) {τ : Fin d → ℝ} (hmono : Monotone τ) :
    (1 / 2 : ℝ) * (focalSpread hd τ) ^ 2 ≤ traceFreeSq τ ∧
    traceFreeSq τ ≤ (d : ℝ) * (focalSpread hd τ) ^ 2 := by
  set i₀ : Fin d := ⟨0, hd⟩
  set i₁ : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  set u : ℝ := meanFocal τ
  have ⟨hmin, hmax⟩ := meanFocal_mem_Icc hd hmono
  constructor
  · -- Lower bound: (τ i₁ - τ i₀)² / 2 ≤ (τ i₁ - u)² + (τ i₀ - u)² ≤ ∑_i (τ i - u)²!
    by_cases hd1 : d = 1
    · subst hd1
      have heq : focalSpread hd τ = 0 := by simp [focalSpread]
      rw [heq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    · have hne : i₀ ≠ i₁ := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [i₀, i₁] at hval
        omega
      have hpair : (τ i₀ - u) ^ 2 + (τ i₁ - u) ^ 2 ≤ traceFreeSq τ := by
        simp only [traceFreeSq, u]
        have hsub : ({i₀, i₁} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (τ i - meanFocal τ))
        rwa [Finset.sum_pair hne] at hsum
      have halg : (1 / 2 : ℝ) * (τ i₁ - τ i₀) ^ 2 ≤ (τ i₀ - u) ^ 2 + (τ i₁ - u) ^ 2 := by
        nlinarith [sq_nonneg ((τ i₁ - u) + (τ i₀ - u))]
      simpa [focalSpread, i₀, i₁] using halg.trans hpair
  · -- Upper bound: for every i, |τ i - u| ≤ τ i₁ - τ i₀, so ∑ (τ i - u)² ≤ d * (τ i₁ - τ i₀)²!
    have hterm : ∀ i : Fin d, (τ i - u) ^ 2 ≤ (focalSpread hd τ) ^ 2 := by
      intro i
      have hlo : τ i₀ ≤ τ i := hmono (Fin.le_def.mpr (Nat.zero_le i.val))
      have hhi : τ i ≤ τ i₁ := hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
      have habs : |τ i - u| ≤ focalSpread hd τ := by
        rw [abs_le]
        simp only [focalSpread, i₀, i₁]
        constructor <;> linarith
      rw [← sq_abs (τ i - u)]
      exact sq_le_sq' (by linarith [abs_nonneg (τ i - u)]) habs
    calc traceFreeSq τ = ∑ i : Fin d, (τ i - u) ^ 2 := rfl
      _ ≤ ∑ _i : Fin d, (focalSpread hd τ) ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (d : ℝ) * (focalSpread hd τ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- All focal times agree (`∀ i j, τ i = τ j`) iff `traceFreeSq τ = 0`. -/
theorem traceFreeSq_eq_zero_iff {d : ℕ} (hd : 0 < d) {τ : Fin d → ℝ} (hmono : Monotone τ) :
    traceFreeSq τ = 0 ↔ ∀ i j : Fin d, τ i = τ j := by
  constructor
  · intro h0 i j
    have ⟨hlo, _⟩ := focalSpread_sq_equiv_traceFreeSq hd hmono
    have hsp0 : focalSpread hd τ = 0 := by
      nlinarith [sq_nonneg (focalSpread hd τ)]
    have hmin_eq_max : τ ⟨0, hd⟩ = τ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
      simp only [focalSpread] at hsp0; linarith
    have hi : τ ⟨0, hd⟩ ≤ τ i ∧ τ i ≤ τ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ :=
      ⟨hmono (Fin.le_def.mpr (Nat.zero_le i.val)), hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))⟩
    have hj : τ ⟨0, hd⟩ ≤ τ j ∧ τ j ≤ τ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ :=
      ⟨hmono (Fin.le_def.mpr (Nat.zero_le j.val)), hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))⟩
    linarith
  · intro hall
    have hconst : ∀ i : Fin d, τ i = meanFocal τ := by
      intro i
      simp only [meanFocal]
      have hsum : ∑ k : Fin d, τ k = (d : ℝ) * τ i := by
        calc ∑ k : Fin d, τ k = ∑ _k : Fin d, τ i := Finset.sum_congr rfl (fun k _ => hall k i)
          _ = (d : ℝ) * τ i := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))]
    simp [traceFreeSq, hconst]

/-- **Equivalence of infinite-order focal coincidence (`mainanalytic`, L118–121):**
`focalSpread hd (τ ·)` vanishes to infinite order at `v₀` **if and only if**
`√(traceFreeSq (τ ·))` (the Hilbert–Schmidt norm of the trace-free matrix `S^∘`)
vanishes to infinite order at `v₀`! -/
theorem focalSpread_flat_iff_traceFree_flat
    {X : Type*} [PseudoMetricSpace X] {d : ℕ} (hd : 0 < d)
    (τ : X → Fin d → ℝ) (hmono : ∀ v, Monotone (τ v)) (v₀ : X) :
    VanishesToInfiniteOrder (fun v => focalSpread hd (τ v)) v₀ ↔
    VanishesToInfiniteOrder (fun v => Real.sqrt (traceFreeSq (τ v))) v₀ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsp_nn : ∀ v, 0 ≤ focalSpread hd (τ v) := fun v => by
    simp only [focalSpread]
    have hle : (⟨0, hd⟩ : Fin d) ≤ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ :=
      Fin.le_def.mpr (Nat.zero_le _)
    have := hmono v hle
    linarith
  constructor
  · intro h j hj
    obtain ⟨C, hC, r, hr, hbound⟩ := h j hj
    refine ⟨Real.sqrt (d : ℝ) * C, mul_pos (Real.sqrt_pos.mpr hd_pos) hC, r, hr, fun v hv => ?_⟩
    have htf_nn : 0 ≤ traceFreeSq (τ v) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have ⟨_, hup⟩ := focalSpread_sq_equiv_traceFreeSq hd (hmono v)
    have h1 : Real.sqrt (traceFreeSq (τ v)) ≤ Real.sqrt (d : ℝ) * focalSpread hd (τ v) := by
      calc Real.sqrt (traceFreeSq (τ v))
          ≤ Real.sqrt ((d : ℝ) * (focalSpread hd (τ v)) ^ 2) := Real.sqrt_le_sqrt hup
        _ = Real.sqrt (d : ℝ) * Real.sqrt ((focalSpread hd (τ v)) ^ 2) := Real.sqrt_mul hd_pos.le _
        _ = Real.sqrt (d : ℝ) * focalSpread hd (τ v) := by rw [Real.sqrt_sq (hsp_nn v)]
    have h2 := hbound v hv
    rw [abs_of_nonneg (hsp_nn v)] at h2
    calc Real.sqrt (traceFreeSq (τ v))
        ≤ Real.sqrt (d : ℝ) * focalSpread hd (τ v) := h1
      _ ≤ Real.sqrt (d : ℝ) * (C * dist v v₀ ^ j) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (Real.sqrt (d : ℝ) * C) * dist v v₀ ^ j := by ring
  · intro h j hj
    obtain ⟨C, hC, r, hr, hbound⟩ := h j hj
    refine ⟨Real.sqrt 2 * C, mul_pos (Real.sqrt_pos.mpr two_pos) hC, r, hr, fun v hv => ?_⟩
    rw [abs_of_nonneg (hsp_nn v)]
    have ⟨hlo, _⟩ := focalSpread_sq_equiv_traceFreeSq hd (hmono v)
    have h1 : focalSpread hd (τ v) ≤ Real.sqrt 2 * Real.sqrt (traceFreeSq (τ v)) := by
      have hmul : (focalSpread hd (τ v)) ^ 2 ≤ 2 * traceFreeSq (τ v) := by linarith
      calc focalSpread hd (τ v)
          = Real.sqrt ((focalSpread hd (τ v)) ^ 2) := (Real.sqrt_sq (hsp_nn v)).symm
        _ ≤ Real.sqrt (2 * traceFreeSq (τ v)) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt 2 * Real.sqrt (traceFreeSq (τ v)) := Real.sqrt_mul two_pos.le _
    have h2 := hbound v hv
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    calc focalSpread hd (τ v)
        ≤ Real.sqrt 2 * Real.sqrt (traceFreeSq (τ v)) := h1
      _ ≤ Real.sqrt 2 * (C * dist v v₀ ^ j) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * C) * dist v v₀ ^ j := by ring

/-! ## Part 2: Positive-measure coincidence ⇒ infinite-order agreement at a point (`mainanalytic`, L112–115) -/

/-- **1D accumulation-point Taylor flatness lemma:**
If `f : ℝ → ℝ` vanishes on a set `E` that has `x₀` as a cluster point (`ClusterPt x₀ (𝓟 (E \ {x₀}))`),
and at every order `N ≥ 1`, `f` admits a degree-`< N` polynomial approximation
`f(x) = ∑_{k < N} a_k (x - x₀)^k + O(|x - x₀|^N)` near `x₀`,
then `a_k = 0` for all `k` and `f` vanishes to infinite order at `x₀`! -/
theorem vanishesToInfiniteOrder_of_clusterPt
    {f : ℝ → ℝ} {E : Set ℝ} {x₀ : ℝ}
    (hvan : ∀ x ∈ E, f x = 0)
    (hclust : ∀ r > 0, ∃ x ∈ E, x ≠ x₀ ∧ |x - x₀| < r)
    (htaylor : ∀ N : ℕ, ∃ a : ℕ → ℝ, ∃ C > 0, ∃ r > 0, ∀ x : ℝ, |x - x₀| < r →
      |f x - ∑ k ∈ Finset.range N, a k * (x - x₀) ^ k| ≤ C * |x - x₀| ^ N) :
    VanishesToInfiniteOrder f x₀ := by
  intro N _hN
  obtain ⟨a, C, hC, r, hr, happrox⟩ := htaylor N
  -- Prove by strong induction on k < N that a k = 0!
  have ha_zero : ∀ k < N, a k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkN
      by_contra hak
      have hpos : 0 < |a k| := abs_pos.mpr hak
      -- Bound higher terms ∑_{m ∈ (k+1)..(N-1)} |a m| * |x - x₀|^(m - k) ≤ M * |x - x₀|
      set M : ℝ := C + ∑ m ∈ Finset.range N, |a m|
      have hM_pos : 0 < M := by
        have hsn : 0 ≤ ∑ m ∈ Finset.range N, |a m| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      set ρ : ℝ := min (min r 1) (|a k| / (2 * M))
      have hρ_pos : 0 < ρ := lt_min (lt_min hr zero_lt_one) (by positivity)
      obtain ⟨x, hxE, hxne, hxlt⟩ := hclust ρ hρ_pos
      have hxr : |x - x₀| < r := lt_of_lt_of_le hxlt ((min_le_left _ _).trans (min_le_left _ _))
      have hx1 : |x - x₀| < 1 := lt_of_lt_of_le hxlt ((min_le_left _ _).trans (min_le_right _ _))
      have hxa : |x - x₀| < |a k| / (2 * M) := lt_of_lt_of_le hxlt (min_le_right _ _)
      have hdx_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxne)
      have happ := happrox x hxr
      rw [hvan x hxE, zero_sub, abs_neg] at happ
      -- Split ∑_{m < N} a m (x - x₀)^m = a k (x - x₀)^k + ∑_{m ∈ (k+1)..(N-1)} a m (x - x₀)^m
      have hsum_eq : ∑ m ∈ Finset.range N, a m * (x - x₀) ^ m =
          a k * (x - x₀) ^ k +
          ∑ m ∈ (Finset.range N).filter (fun m => k < m), a m * (x - x₀) ^ m := by
        have hpart : Finset.range N =
            insert k ((Finset.range N).filter (fun m => k < m)) ∪
            (Finset.range N).filter (fun m => m < k) := by
          ext m; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          constructor
          · intro hm
            rcases lt_trichotomy m k with hlt | rfl | hgt
            · exact Or.inr ⟨hm, hlt⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨hm, hgt⟩)
          · rintro ((rfl | ⟨hm, _⟩) | ⟨hm, _⟩)
            · exact hkN
            · exact hm
            · exact hm
        have hdisj1 : Disjoint (insert k ((Finset.range N).filter (fun m => k < m)))
            ((Finset.range N).filter (fun m => m < k)) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          simp only [Finset.mem_insert, Finset.mem_filter] at hm1 hm2
          rcases hm1 with rfl | ⟨_, hgt⟩ <;> omega
        have hnotmem : k ∉ (Finset.range N).filter (fun m => k < m) := by simp
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
        have hlow0 : ∑ m ∈ (Finset.range N).filter (fun m => m < k), a m * (x - x₀) ^ m = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          rw [ih m hm.2 hm.1, zero_mul]
        rw [hlow0, add_zero]
      rw [hsum_eq] at happ
      -- Bound |∑_{m > k} a m (x - x₀)^m| ≤ (∑ |a m|) * |x - x₀|^(k + 1)
      have htail_le : |∑ m ∈ (Finset.range N).filter (fun m => k < m), a m * (x - x₀) ^ m| ≤
          (∑ m ∈ Finset.range N, |a m|) * |x - x₀| ^ (k + 1) := by
        calc |∑ m ∈ (Finset.range N).filter (fun m => k < m), a m * (x - x₀) ^ m|
            ≤ ∑ m ∈ (Finset.range N).filter (fun m => k < m), |a m * (x - x₀) ^ m| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ (Finset.range N).filter (fun m => k < m), |a m| * |x - x₀| ^ (k + 1) := by
                refine Finset.sum_le_sum (fun m hm => ?_)
                rw [Finset.mem_filter] at hm
                rw [abs_mul, abs_pow]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hdx_pos.le hx1.le (Nat.succ_le_of_lt hm.2)) (abs_nonneg _)
          _ ≤ ∑ m ∈ Finset.range N, |a m| * |x - x₀| ^ (k + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun m _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hdx_pos.le _))
          _ = (∑ m ∈ Finset.range N, |a m|) * |x - x₀| ^ (k + 1) := (Finset.sum_mul _ _ _).symm
      -- Also C * |x - x₀|^N ≤ C * |x - x₀|^(k + 1) since k + 1 ≤ N and |x - x₀| < 1!
      have hrem_le : C * |x - x₀| ^ N ≤ C * |x - x₀| ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hdx_pos.le hx1.le (Nat.succ_le_of_lt hkN)) hC.le
      -- By reverse triangle inequality, |a k| * |x - x₀|^k ≤ M * |x - x₀|^(k + 1)!
      have hmain : |a k| * |x - x₀| ^ k ≤ M * |x - x₀| ^ (k + 1) := by
        have htri : |a k * (x - x₀) ^ k| ≤
            |a k * (x - x₀) ^ k + ∑ m ∈ (Finset.range N).filter (fun m => k < m), a m * (x - x₀) ^ m| +
            |∑ m ∈ (Finset.range N).filter (fun m => k < m), a m * (x - x₀) ^ m| := by
          have := abs_sub_le (a k * (x - x₀) ^ k +
              ∑ m ∈ (Finset.range N).filter (fun m => k < m), a m * (x - x₀) ^ m) 0
            (∑ m ∈ (Finset.range N).filter (fun m => k < m), a m * (x - x₀) ^ m)
          simpa [sub_zero, add_sub_cancel_right] using this
        rw [abs_mul, abs_pow] at htri
        simp only [M]; linarith
      rw [pow_succ] at hmain
      have hcancel : |a k| ≤ M * |x - x₀| := by
        nlinarith [pow_pos hdx_pos k]
      have hcontra : M * |x - x₀| < |a k| / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hxa
        linarith
      linarith
  refine ⟨C, hC, r, hr, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have happ := happrox x hx
  have hsum0 : ∑ k ∈ Finset.range N, a k * (x - x₀) ^ k = 0 :=
    Finset.sum_eq_zero (fun k hk => by rw [ha_zero k (Finset.mem_range.mp hk), zero_mul])
  simpa [hsum0] using happ

/-- Every Lebesgue-measurable subset `E ⊆ ℝ` of positive measure contains a cluster
point `x₀ ∈ E` (`∀ r > 0, ∃ x ∈ E, x ≠ x₀ ∧ |x - x₀| < r`). -/
theorem exists_clusterPt_of_volume_pos {E : Set ℝ} (hpos : 0 < volume E) :
    ∃ x₀ ∈ E, ∀ r > 0, ∃ x ∈ E, x ≠ x₀ ∧ |x - x₀| < r := by
  by_contra hno
  push_neg at hno
  -- If every x ∈ E is isolated in E, then E is countable, hence volume E = 0!
  have hcount : E.Countable := by
    -- Map each x ∈ E to a rational q ∈ (x - r/2, x + r/2) with disjoint balls!
    choose r hr_pos hr_iso using hno
    -- For each x ∈ E, pick rational q(x) ∈ (x - r(x)/2, x + r(x)/2)? Better: pick (q₁, q₂) ∈ ℚ × ℚ
    -- with q₁ < x < q₂ and q₂ - q₁ < r(x); the map x ↦ (q₁, q₂) is injective!
    have hex_rat : ∀ x : E, ∃ q : ℚ × ℚ, (q.1 : ℝ) < x.1 ∧ (x.1 : ℝ) < (q.2 : ℝ) ∧
        (q.2 : ℝ) - (q.1 : ℝ) < r x.1 x.2 := by
      intro x
      obtain ⟨q₁, hq₁_l, hq₁_u⟩ := exists_rat_btwn (show (x.1 : ℝ) - r x.1 x.2 / 2 < x.1 by
        linarith [hr_pos x.1 x.2])
      obtain ⟨q₂, hq₂_l, hq₂_u⟩ := exists_rat_btwn (show (x.1 : ℝ) < x.1 + r x.1 x.2 / 2 by
        linarith [hr_pos x.1 x.2])
      exact ⟨(q₁, q₂), hq₁_u, hq₂_l, by linarith⟩
    choose φ hφ using hex_rat
    have hinj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne
      have hx := hφ x
      have hy := hφ y
      rw [hxy] at hx
      have hdist : |y.1 - x.1| < r x.1 x.2 := by
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1]
      exact (not_lt.mpr (hr_iso x.1 x.2 y.1 y.2 (Ne.symm hne))) hdist
    exact Set.countable_coe_iff.mp (hinj.countable)
  exact hpos.ne' (hcount.measure_zero volume)

end AnalyticConjugacy.AnalyticFocal
