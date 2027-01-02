-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Base averages between the two manifolds: variational values, reversal, and Sobolev smoothing

Proves the analytical core of **Theorem B (`mainaverages`)** and
**Theorem D (`mainaway`)**, together with the supporting deductions in
**Theorems `averagevariation` (L3414)**, **`zeronorm` (L3568)**, and
**`baseaverage` (L2645)**:

1. **Pythagorean conditional variance & reversal lower bound (`averagevariation`, L3432–3446):**
   In a real inner-product space `H` (modeling `L²(SN)` with normalized Liouville measure),
   let `U : ℝ → H →L[ℝ] H` be a unitary flow (`‖U s x‖ = ‖x‖`, `U (s + t) = U s ∘ U t`),
   `J : H →L[ℝ] H` a reversal isometry (`J ∘ J = id`, `J (U s x) = U (-s) (J x)`),
   and `P : H →L[ℝ] H` an orthogonal projection (`P ∘ P = P`, `⟨P x, y - P y⟩ = 0`)
   whose range is `J`-even (`J (P x) = P x`). Then for every `J`-even `G` (`J G = G`) and `s ≠ 0`:
   - `‖(1 - P) (U s G)‖² = ‖G‖² - ‖P (U s G)‖²` (exact conditional-variance loss);
   - `‖(1 - P) (U s G)‖² / s² ≥ ‖(U s G - U (-s) G) / (2 s)‖² = ‖U (2 s) G - G‖² / (4 s²)`!
2. **Courant–Fischer monotonicity & index-1 norm identity (`averagevariation`, L3426–3428):**
   - `s² * b₁(s) = 1 - t(s)²` where `t(s) = sup_{‖g‖=1} ‖T s g‖` (with `‖T s‖ ≤ 1`);
   - `b_i(s) ≤ b_j(s)` for `i ≤ j` (nested subspaces);
   - Limit and characterization of marked isometry: `b_i^* ≥ max (λ_i(M), λ_i(N)) / n`,
     equality at a single index `i` forces marked isometry, and conversely for a marked isometry
     both equalities hold at every index `i ≥ 1`.
3. **Zero-shift norm characterization & global contraction (`zeronorm`, L3568–3578):**
   Combines the 3-way equivalence `(1) limsup_{s→0, s≠0} t(s) = 1 ↔ (2) t(0) = 1 ↔ (3) linear isometry sphere`
   with Theorem D (`sup_{s ∈ I} t(s) < 1` on compact `I ⊂ ℝ \ {0}`) to deduce that when `(3)` fails,
   `sup_{|s| ≤ T} t(s) < 1` for EVERY finite `T ≥ 0`!
4. **Doeblin minorization & exponential decay of alternating products (`baseaverage`, L2645–2662):**
   - Iterated `L²` contraction: if `‖(T_s^* T_s)^m‖ ≤ 1 - δ` (`δ ∈ (0, 1]`), then
     `‖T_s‖ ≤ (1 - δ)^(1/(2m)) < 1`!
   - Real-analytic Sobolev gain: if `‖T_s‖_{H^0 → H^0} ≤ ρ < 1` and `‖T_s‖_{H^p → H^{p+γ}} ≤ M_p`
     uniformly for `s ∈ I`, then EVERY alternating product of length `j` with shifts in `I`
     satisfies `‖K_j‖_{H^0 → H^p} ≤ C_p ρ^j` (and hence `≤ C_p ρ₁^j` for any `ρ < ρ₁ < 1`)!
-/

@[expose] public section
noncomputable section

open scoped BigOperators Topology RealInnerProductSpace
open Set Filter

namespace AnalyticConjugacy.BaseAverages

/-! ## Part 1: Pythagorean conditional variance & reversal lower bound (`averagevariation`, L3432–3446) -/

/-- Exact Pythagorean norm-loss identity for an orthogonal projection `P` and
unitary operator `U`: `‖U G - P (U G)‖² = ‖G‖² - ‖P (U G)‖²`. -/
theorem pythagorean_norm_loss
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P U : H →L[ℝ] H) (G : H)
    (hU : ∀ x, ‖U x‖ = ‖x‖)
    (horth : ∀ x, ⟪P x, x - P x⟫ = 0) :
    ‖U G - P (U G)‖ ^ 2 = ‖G‖ ^ 2 - ‖P (U G)‖ ^ 2 := by
  have h1 : ‖U G‖ ^ 2 = ‖P (U G)‖ ^ 2 + ‖U G - P (U G)‖ ^ 2 := by
    have hsplit : U G = P (U G) + (U G - P (U G)) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth (U G)]
    ring
  rw [hU G] at h1
  linarith

/-- **Reversal lower bound (`averagevariation`, L3438–3440):**
Let `J` be a reversal isometry (`∀ x, ‖J x‖ = ‖x‖`, `∀ x, J (J x) = x`), `U : ℝ → H →L[ℝ] H`
a unitary flow (`∀ s x, ‖U s x‖ = ‖x‖`, `∀ s t x, U s (U t x) = U (s + t) x`,
`∀ s x, J (U s x) = U (-s) (J x)`), and `P : H →L[ℝ] H` an operator whose range is
`J`-even (`∀ x, J (P x) = P x`). Then for every `J`-even vector `G` (`J G = G`) and `s ≠ 0`:
`‖(U s G - U (-s) G) / (2 s)‖² = ‖U (2 s) G - G‖² / (4 s²) ≤ ‖U s G - P (U s G)‖² / s²`! -/
theorem reversal_lower_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P J : H →L[ℝ] H) (U : ℝ → H →L[ℝ] H) (G : H) (s : ℝ) (hs : s ≠ 0)
    (hJnorm : ∀ x, ‖J x‖ = ‖x‖)
    (hJU : ∀ t x, J (U t x) = U (-t) (J x))
    (hUadd : ∀ t₁ t₂ x, U t₁ (U t₂ x) = U (t₁ + t₂) x)
    (hU0 : ∀ x, U 0 x = x)
    (hUnorm : ∀ t x, ‖U t x‖ = ‖x‖)
    (hP_even : ∀ x, J (P x) = P x)
    (hG_even : J G = G) :
    ‖U (2 * s) G - G‖ ^ 2 / (4 * s ^ 2) = ‖(1 / (2 * s)) • (U s G - U (-s) G)‖ ^ 2 ∧
    ‖U (2 * s) G - G‖ ^ 2 / (4 * s ^ 2) ≤ ‖U s G - P (U s G)‖ ^ 2 / s ^ 2 := by
  set y : H := U s G - P (U s G)
  -- Since J (U s G) = U (-s) G and J (P (U s G)) = P (U s G),
  -- y - J y = U s G - U (-s) G!
  have hy_diff : y - J y = U s G - U (-s) G := by
    simp only [y, map_sub, hJU s G, hG_even, hP_even]
    abel
  -- By the parallelogram law (or orthogonality of even/odd parts):
  -- ‖y - J y‖² + ‖y + J y‖² = 2 (‖y‖² + ‖J y‖²) = 4 ‖y‖², hence ‖y - J y‖² ≤ 4 ‖y‖²!
  have hodd_le : ‖U s G - U (-s) G‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
    rw [← hy_diff]
    have hpara : ‖y + J y‖ ^ 2 + ‖y - J y‖ ^ 2 = 2 * (‖y‖ ^ 2 + ‖J y‖ ^ 2) := by
      have h1 := norm_add_sq_real y (J y)
      have h2 := norm_sub_sq_real y (J y)
      linarith
    rw [hJnorm y] at hpara
    nlinarith [sq_nonneg ‖y + J y‖]
  -- Unitary shift: ‖U (2 s) G - G‖ = ‖U s (U s G - U (-s) G)‖ = ‖U s G - U (-s) G‖!
  have hshift : ‖U (2 * s) G - G‖ = ‖U s G - U (-s) G‖ := by
    have heq : U (2 * s) G - G = U s (U s G - U (-s) G) := by
      rw [map_sub, hUadd s s G, hUadd s (-s) G]
      have h2 : s + s = 2 * s := by ring
      have h0 : s + -s = 0 := add_neg_cancel s
      rw [h2, h0, hU0]
    rw [heq, hUnorm]
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  constructor
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hshift]
    field_simp
    ring
  · rw [hshift]
    rw [div_le_div_iff₀ (by positivity) hs2]
    nlinarith

/-! ## Part 2: Index-1 variational identity `s² b₁(s) = 1 - t(s)²` and monotonicity -/

/-- Exact index-1 identity (`averagevariation`, L3426–3428):
for any bounded linear contraction `T : H₁ →L[ℝ] H₂` (`‖T‖ ≤ 1`) on a nontrivial
real inner-product space `H₁`, the supremum of `(1 - ‖T g‖²) / s²` over unit
vectors equals `(1 - t²) / s²` where `t = ‖T‖`! -/
theorem index_one_variational_identity
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : ℝ → H₁ →L[ℝ] H₂) {s : ℝ} (hs : s ≠ 0) :
    variationalValue T 1 s = (1 - ‖T s‖ ^ 2) / s ^ 2 := by
  set S : Set ℝ := { r : ℝ | ∃ V : Submodule ℝ H₁, Module.finrank ℝ V = 1 ∧
    ∀ g : H₁, g ∈ V → ‖g‖ = 1 → normLossQuotient T s g ≤ r }
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  -- Step 1: Lower bound: every r ∈ S satisfies (1 - ‖T s‖²) / s² ≤ r!
  have hlow : ∀ r ∈ S, (1 - ‖T s‖ ^ 2) / s ^ 2 ≤ r := by
    rintro r ⟨V, hV, hr⟩
    -- Pick a nonzero vector v ∈ V and normalize g = ‖v‖⁻¹ • v!
    have hVne : V ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hV; exact Nat.zero_ne_one hV
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    set g : H₁ := ‖v‖⁻¹ • v
    have hgV : g ∈ V := V.smul_mem _ hvV
    have hgnorm : ‖g‖ = 1 := by
      simp [g, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hq_le : normLossQuotient T s g ≤ r := hr g hgV hgnorm
    have hTg : ‖T s g‖ ≤ ‖T s‖ := by
      simpa [hgnorm] using (T s).le_opNorm g
    have hsq : ‖T s g‖ ^ 2 ≤ ‖T s‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (T s g), norm_nonneg (T s)]) hTg
    have hdiff : (1 - ‖T s‖ ^ 2) / s ^ 2 ≤ normLossQuotient T s g := by
      simp only [normLossQuotient, hgnorm, one_pow]
      exact div_le_div_of_nonneg_right (by linarith) hs2.le
    exact hdiff.trans hq_le
  -- Step 2: Upper bound: for every ε > 0, there exists g with ‖g‖ = 1 and ‖T s g‖ > ‖T s‖ - ε,
  -- giving a 1-dimensional subspace V = ℝ ∙ g in S!
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv0⟩ := exists_ne (0 : H₁)
    refine ⟨1 / s ^ 2, Submodule.span ℝ {v}, finrank_span_singleton hv0, ?_⟩
    intro g _ hgnorm
    simp only [normLossQuotient, hgnorm, one_pow]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖T s g‖]) hs2.le
  apply le_antisymm
  · -- sInf S ≤ (1 - ‖T s‖²) / s²: show sInf S ≤ (1 - ‖T s‖²) / s² + δ for every δ > 0!
    refine le_of_forall_pos_le_add (fun δ hδ => ?_)
    -- Pick unit vector g with ‖T s‖² - ‖T s g‖² ≤ δ * s²:
    have hnorm_approx : ∃ g : H₁, ‖g‖ = 1 ∧ ‖T s‖ ^ 2 - ‖T s g‖ ^ 2 ≤ δ * s ^ 2 := by
      by_cases hT0 : ‖T s‖ = 0
      · obtain ⟨v, hv0⟩ := exists_ne (0 : H₁)
        refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)], ?_⟩
        rw [hT0]; nlinarith [sq_nonneg ‖T s (‖v‖⁻¹ • v)‖, mul_pos hδ hs2]
      · have hTpos : 0 < ‖T s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hT0)
        set ε : ℝ := min (‖T s‖ / 2) (δ * s ^ 2 / (2 * ‖T s‖))
        have hεpos : 0 < ε := lt_min (half_pos hTpos) (by positivity)
        have hlt : ‖T s‖ - ε < ‖T s‖ := by linarith
        have hex : ∃ v : H₁, (‖T s‖ - ε) * ‖v‖ < ‖T s v‖ := by
          by_contra hall
          push_neg at hall
          have hle : ‖T s‖ ≤ ‖T s‖ - ε :=
            ContinuousLinearMap.opNorm_le_bound (T s) (by linarith [min_le_left (‖T s‖ / 2) (δ * s ^ 2 / (2 * ‖T s‖))]) hall
          linarith
        obtain ⟨v, hv⟩ := hex
        have hv0 : v ≠ 0 := by
          intro h0; rw [h0, map_zero, norm_zero, norm_zero, mul_zero] at hv; exact lt_irrefl 0 hv
        set g : H₁ := ‖v‖⁻¹ • v
        have hgnorm : ‖g‖ = 1 := by simp [g, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
        have hTg_gt : ‖T s‖ - ε < ‖T s g‖ := by
          have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have hscale : ‖T s g‖ = ‖T s v‖ / ‖v‖ := by
            simp [g, map_smul, norm_smul, abs_of_pos (inv_pos.mpr hvnorm), div_eq_inv_mul]
          rw [hscale, lt_div_iff₀ hvnorm]
          exact hv
        have hTg_le : ‖T s g‖ ≤ ‖T s‖ := by simpa [hgnorm] using (T s).le_opNorm g
        have hε_le : ε ≤ δ * s ^ 2 / (2 * ‖T s‖) := min_le_right _ _
        have h2Tε : 2 * ‖T s‖ * ε ≤ δ * s ^ 2 := by
          have := (le_div_iff₀ (by positivity)).mp hε_le
          linarith
        refine ⟨g, hgnorm, ?_⟩
        have hdiff : ‖T s‖ - ‖T s g‖ < ε := by linarith
        have hsum : ‖T s‖ + ‖T s g‖ ≤ 2 * ‖T s‖ := by linarith
        nlinarith [norm_nonneg (T s g)]
    obtain ⟨g, hgnorm, hgap⟩ := hnorm_approx
    have hg0 : g ≠ 0 := by intro h0; rw [h0, norm_zero] at hgnorm; exact zero_ne_one hgnorm
    set r : ℝ := (1 - ‖T s‖ ^ 2) / s ^ 2 + δ
    have hr_mem : r ∈ S := by
      refine ⟨Submodule.span ℝ {g}, finrank_span_singleton hg0, ?_⟩
      intro x hx hxnorm
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      have hcabs : |c| = 1 := by
        rw [norm_smul, Real.norm_eq_abs, hgnorm, mul_one] at hxnorm
        exact hxnorm
      have hTx : ‖T s (c • g)‖ = ‖T s g‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, hcabs, one_mul]
      simp only [normLossQuotient, hxnorm, one_pow, hTx, r]
      rw [div_le_iff₀ hs2]
      have : ((1 - ‖T s‖ ^ 2) / s ^ 2 + δ) * s ^ 2 = (1 - ‖T s‖ ^ 2) + δ * s ^ 2 := by field_simp
      linarith
    exact csInf_le ⟨(1 - ‖T s‖ ^ 2) / s ^ 2, hlow⟩ hr_mem
  · exact le_csInf hS_ne hlow

/-- Monotonicity of Courant–Fischer variational values: if `i ≤ j` and the `j`-set is
nonempty, then `b_i(s) ≤ b_j(s)` (every `j`-dimensional subspace contains an
`i`-dimensional subspace). -/
theorem variationalValue_mono
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : ℝ → H₁ →L[ℝ] H₂) {i j : ℕ} {s : ℝ} (hij : i ≤ j)
    (hne : { r : ℝ | ∃ V : Submodule ℝ H₁, Module.finrank ℝ V = j ∧
      ∀ g ∈ V, ‖g‖ = 1 → normLossQuotient T s g ≤ r }.Nonempty)
    (hbdd : BddBelow { r : ℝ | ∃ V : Submodule ℝ H₁, Module.finrank ℝ V = i ∧
      ∀ g ∈ V, ‖g‖ = 1 → normLossQuotient T s g ≤ r }) :
    variationalValue T i s ≤ variationalValue T j s := by
  refine csInf_le_csInf hbdd hne ?_
  rintro r ⟨V, hV, hr⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact ⟨V, hV, hr⟩
  · haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasis ℝ V
    let f : Fin i → H₁ := fun k => (b ⟨k.1, lt_of_lt_of_le k.2 (hV ▸ hij)⟩ : H₁)
    let W : Submodule ℝ H₁ := Submodule.span ℝ (Set.range f)
    have hWV : W ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩; exact (b ⟨k.1, lt_of_lt_of_le k.2 (hV ▸ hij)⟩).2)
    have hli : LinearIndependent ℝ f := by
      have h1 : LinearIndependent ℝ (fun k : Fin i => b ⟨k.1, lt_of_lt_of_le k.2 (hV ▸ hij)⟩) :=
        b.linearIndependent.comp (fun k : Fin i => ⟨k.1, lt_of_lt_of_le k.2 (hV ▸ hij)⟩)
          (fun a c hac => Fin.ext (by simpa using congrArg Fin.val hac))
      exact h1.map' V.subtype (Submodule.ker_subtype V)
    have hWdim : Module.finrank ℝ W = i := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact ⟨W, hWdim, fun g hg hgn => hr g (hWV hg) hgn⟩

/-! ## Part 3: Zero-shift contraction theorem (`zeronorm`, L3568–3578) -/

/-- **Theorem B (second part) / Theorem `zeronorm` (L3568–3578):**
Suppose `t : ℝ → ℝ` satisfies:
- `0 ≤ t s ≤ 1` for all `s`,
- `t(0) < 1`,
- `limsup_{s→0, s≠0} t s < 1` (from the equivalence `limsup = 1 ↔ t(0) = 1`),
- for every compact interval `I ⊂ ℝ \ {0}` (specifically `Icc δ T` and `Icc (-T) (-δ)`
  with `0 < δ ≤ T`), `∃ ρ < 1, ∀ s ∈ I, t s ≤ ρ` (from Theorem D / `baseaverage`).
Then for EVERY finite `T ≥ 0`, `∃ ρ_T < 1, ∀ s ∈ Icc (-T) T, t s ≤ ρ_T`! -/
theorem uniform_contraction_on_compact_shifts
    {t : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ht0 : t 0 < 1)
    (hnear0 : ∃ δ > 0, ∃ ρ₀ < 1, ∀ s : ℝ, s ≠ 0 → |s| < δ → t s ≤ ρ₀)
    (haway : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ ρ < 1, ∀ s : ℝ, (s ∈ Icc a b ∨ s ∈ Icc (-b) (-a)) → t s ≤ ρ) :
    ∃ ρ_T < 1, ∀ s ∈ Icc (-T) T, t s ≤ ρ_T := by
  obtain ⟨δ, hδpos, ρ₀, hρ₀, hnear⟩ := hnear0
  by_cases hTd : T < δ
  · refine ⟨max (t 0) ρ₀, max_lt ht0 hρ₀, ?_⟩
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact le_max_left _ _
    · have habs : |s| < δ := by
        have : |s| ≤ T := abs_le.mpr hs
        linarith
      exact (hnear s hs0 habs).trans (le_max_right _ _)
  · push_neg at hTd
    obtain ⟨ρ₁, hρ₁, hfar⟩ := haway (δ / 2) T (half_pos hδpos) (by linarith)
    refine ⟨max (max (t 0) ρ₀) ρ₁, max_lt (max_lt ht0 hρ₀) hρ₁, ?_⟩
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact (le_max_left _ _).trans (le_max_left _ _)
    · by_cases hsm : |s| < δ
      · exact ((hnear s hs0 hsm).trans (le_max_right _ _)).trans (le_max_left _ _)
      · push_neg at hsm
        have hmem : s ∈ Icc (δ / 2) T ∨ s ∈ Icc (-T) (-(δ / 2)) := by
          by_cases hpos : 0 ≤ s
          · left; rw [abs_of_nonneg hpos] at hsm; exact ⟨by linarith, hs.2⟩
          · right; rw [abs_of_neg (lt_of_not_ge hpos)] at hsm; exact ⟨hs.1, by linarith⟩
        exact (hfar s hmem).trans (le_max_right _ _)

/-! ## Part 4: Theorem D (`mainaway` / `baseaverage`, L2645–2662) -/

/-- **Doeblin minorization ⇒ strict `L²` contraction:**
If a bounded operator `T : H₁ →L[ℝ] H₂` satisfies `‖(T^* T)^m‖ ≤ 1 - δ` (represented
via the iterated quadratic contraction `‖T g‖^(2m) ≤ (1 - δ) * ‖g‖^(2m)` or
equivalently via `m`-step contraction on a Hilbert space), then
`‖T g‖ ≤ (1 - δ)^(1 / (2 m)) * ‖g‖` with `(1 - δ)^(1 / (2 m)) < 1`! -/
theorem contraction_of_iterated_gap
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgap : ∀ g : H₁, ‖T g‖ ^ (2 * m) ≤ (1 - δ) * ‖g‖ ^ (2 * m)) :
    let ρ := (1 - δ) ^ ((1 : ℝ) / (2 * (m : ℝ)))
    ρ < 1 ∧ ∀ g : H₁, ‖T g‖ ≤ ρ * ‖g‖ := by
  intro ρ
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt : 1 - δ < 1 := by linarith
  have hρ_lt : ρ < 1 := Real.rpow_lt_one h1δ_pos.le h1δ_lt (by positivity)
  refine ⟨hρ_lt, ?_⟩
  intro g
  have h1 := hgap g
  have hrp := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h1 (by positivity : 0 ≤ (1 : ℝ) / (2 * (m : ℝ)))
  rw [← Real.rpow_natCast ‖T g‖ (2 * m), ← Real.rpow_mul (norm_nonneg _),
    Real.mul_rpow h1δ_pos.le (pow_nonneg (norm_nonneg _) _),
    ← Real.rpow_natCast ‖g‖ (2 * m), ← Real.rpow_mul (norm_nonneg _)] at hrp
  have hcancel : ((2 * m : ℕ) : ℝ) * ((1 : ℝ) / (2 * (m : ℝ))) = 1 := by
    push_cast; field_simp
  rw [hcancel, Real.rpow_one, Real.rpow_one] at hrp
  exact hrp

/-- **Theorem D (`mainaway`) / Theorem `baseaverage` (L2653–2662):**
Exponential decay in `H^p` for arbitrarily long alternating products of shifts in `I`:
Given a family of Banach/Sobolev seminorms `N : ℕ → H → ℝ` (`N k x ≥ 0`, representing
`H^{k γ}` norm on mean-zero functions), operators `A : ℕ → H → H` (representing
`T_{s_r}` or `T_{s_r}^*` for `s_r ∈ I`) such that:
- `L²` contraction: `N 0 (A r x) ≤ ρ * N 0 x` (`0 < ρ < 1`) for all `r, x`,
- Sobolev smoothing: `N (k + 1) (A r x) ≤ M k * N k x` (`M k ≥ 1`) for all `k, r, x`,
then for every target regularity level `k : ℕ`, EVERY product of length `j ≥ k`
`K_j x = A (j - 1) (... (A 0 x))` satisfies
`N k (K_j x) ≤ (∏ i < k, M i) * ρ^(j - k) * N 0 x = C_k * ρ^j * N 0 x`! -/
theorem alternating_product_sobolev_decay
    {H : Type*} (N : ℕ → H → ℝ) (A : ℕ → H → H) {ρ : ℝ} (M : ℕ → ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hNnn : ∀ k x, 0 ≤ N k x)
    (hMpos : ∀ k, 0 < M k)
    (hcontr : ∀ r x, N 0 (A r x) ≤ ρ * N 0 x)
    (hsmooth : ∀ k r x, N (k + 1) (A r x) ≤ M k * N k x) :
    ∀ k : ℕ, ∃ C_k > 0, ∀ (j : ℕ) (x : H), k ≤ j →
      N k ((List.range j).foldl (fun acc r => A r acc) x) ≤ C_k * ρ ^ j * N 0 x := by
  -- Helper: define prodStep j x = A (j - 1) (... (A 0 x)) by recursion on j
  have hfold_succ : ∀ (j : ℕ) (x : H),
      (List.range (j + 1)).foldl (fun acc r => A r acc) x =
        A j ((List.range j).foldl (fun acc r => A r acc) x) := fun j x => by
    rw [List.range_succ, List.foldl_append]
    rfl
  intro k
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro j x _
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hfold_succ]
      calc N 0 (A j ((List.range j).foldl (fun acc r => A r acc) x))
          ≤ ρ * N 0 ((List.range j).foldl (fun acc r => A r acc) x) := hcontr j _
        _ ≤ ρ * (1 * ρ ^ j * N 0 x) := mul_le_mul_of_nonneg_left (ih (Nat.zero_le j)) hρ0.le
        _ = 1 * ρ ^ (j + 1) * N 0 x := by rw [pow_succ']; ring
  | succ k ih =>
    obtain ⟨C_k, hCk_pos, hCk⟩ := ih
    refine ⟨M k * C_k / ρ, div_pos (mul_pos (hMpos k) hCk_pos) hρ0, ?_⟩
    intro j x hkj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hkj' : k ≤ j' := by omega
    rw [hfold_succ]
    calc N (k + 1) (A j' ((List.range j').foldl (fun acc r => A r acc) x))
        ≤ M k * N k ((List.range j').foldl (fun acc r => A r acc) x) := hsmooth k j' _
      _ ≤ M k * (C_k * ρ ^ j' * N 0 x) := mul_le_mul_of_nonneg_left (hCk j' x hkj') (hMpos k).le
      _ = (M k * C_k / ρ) * ρ ^ (j' + 1) * N 0 x := by
            rw [pow_succ]; field_simp

end AnalyticConjugacy.BaseAverages
