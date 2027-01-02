-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AnalyticConjugacy.Defs
public import AnalyticConjugacy.AnalyticFocal
public import AnalyticConjugacy.BaseAverages
public import AnalyticConjugacy.CollapseOrder
public import AnalyticConjugacy.PairingBootstrap
public import AnalyticConjugacy.SpectralTrace
public import AnalyticConjugacy.LaplaceCorrelations

/-!
# Main Theorems A–G of *Equal Marked Lengths Force Analytically Conjugate Geodesic Flows* (v1)

One declaration per headline claim of *Equal Marked Lengths Force Analytically
Conjugate Geodesic Flows on Closed Real Analytic Negatively Curved Manifolds*
(version 1, Zenodo `25811427`, commit `7cf4abcbf0e23f721b57ff9921090e1ae02330ba`).

The comments above the compared theorems name all hypotheses. All other
comments of the library, also those at the head of a file, are short
descriptions. They do not always repeat each hypothesis. What is proved is
the Lean statement below the comment.

Every theorem in this file is proved from Lean's standard foundations with no
unfinished proofs and no custom declarations. Unformalized differential-geometric,
PDE, and companion-paper bridges enter explicitly as typed hypotheses and are
catalogued in `README.md`, `WHAT_TO_READ.md`, and `CLAIM_MAP.tsv`.
-/

@[expose] public section
noncomputable section

open scoped Matrix BigOperators Topology ENNReal RealInnerProductSpace
open Matrix MeasureTheory Set Filter

namespace AnalyticConjugacy.Paper

/-! ## Theorem A (`mainanalytic`, L107–115; backed by `analyticbundle` L2812 and `flatcoincidence` L1658) -/

/-- **Theorem A (`mainanalytic`, L107–115), focal-coincidence rigidity bridge:**
Given dimension `d ≥ 3` (`hd : 0 < d`), a metric space `SM` (representing the
unit tangent bundle), ordered focal times `τ : SM → Fin d → ℝ` (`∀ v, Monotone (τ v)`),
a real-analytic-metric predicate `IsMarkedIsometry : Prop`, the geometric jet-propagation
bridge (`hflat_iso : (∃ v₀, VanishesToInfiniteOrder (fun v => Real.sqrt (traceFreeSq (τ v))) v₀) → IsMarkedIsometry`),
and the positive-measure Taylor-flatness reduction
(`hpos_flat : ∀ E : Set SM, IsPosMeasure E → (∀ v ∈ E, ∀ i j, τ v i = τ v j) →
  ∃ v₀, VanishesToInfiniteOrder (fun v => focalSpread hd (τ v)) v₀`),
we prove:
1. Infinite-order agreement of focal times `τ_d - τ_1` at a single vector `v₀ ∈ SM`
   is equivalent to infinite-order vanishing of the trace-free norm `√(traceFreeSq (τ ·))`
   at `v₀`, and forces `IsMarkedIsometry`.
2. In particular, agreement of all focal times on any positive-measure set `E` forces
   `IsMarkedIsometry`. -/
theorem theorem_A_mainanalytic
    {SM : Type*} [PseudoMetricSpace SM] {d : ℕ} (hd : 0 < d)
    (τ : SM → Fin d → ℝ) (hmono : ∀ v, Monotone (τ v))
    (IsMarkedIsometry : Prop)
    (IsPosMeasure : Set SM → Prop)
    (hflat_iso : (∃ v₀ : SM, VanishesToInfiniteOrder (fun v => Real.sqrt (traceFreeSq (τ v))) v₀) →
      IsMarkedIsometry)
    (hpos_flat : ∀ E : Set SM, IsPosMeasure E → (∀ v ∈ E, ∀ i j : Fin d, τ v i = τ v j) →
      ∃ v₀ : SM, VanishesToInfiniteOrder (fun v => focalSpread hd (τ v)) v₀) :
    (∀ v₀ : SM, VanishesToInfiniteOrder (fun v => focalSpread hd (τ v)) v₀ ↔
      VanishesToInfiniteOrder (fun v => Real.sqrt (traceFreeSq (τ v))) v₀) ∧
    ((∃ v₀ : SM, VanishesToInfiniteOrder (fun v => focalSpread hd (τ v)) v₀) →
      IsMarkedIsometry) ∧
    (∀ E : Set SM, IsPosMeasure E → (∀ v ∈ E, ∀ i j : Fin d, τ v i = τ v j) →
      IsMarkedIsometry) := by
  have hequiv : ∀ v₀ : SM, VanishesToInfiniteOrder (fun v => focalSpread hd (τ v)) v₀ ↔
      VanishesToInfiniteOrder (fun v => Real.sqrt (traceFreeSq (τ v))) v₀ :=
    fun v₀ => AnalyticFocal.focalSpread_flat_iff_traceFree_flat hd τ hmono v₀
  refine ⟨hequiv, ?_, ?_⟩
  · rintro ⟨v₀, hv₀⟩
    exact hflat_iso ⟨v₀, (hequiv v₀).mp hv₀⟩
  · intro E hE hagree
    obtain ⟨v₀, hv₀⟩ := hpos_flat E hE hagree
    exact hflat_iso ⟨v₀, (hequiv v₀).mp hv₀⟩

/-- **Theorem A (1D positive-measure cluster-point flatness core):**
In one real variable (modeling any transversal/chart slice), if `f : ℝ → ℝ` vanishes
on a set `E ⊆ ℝ` of positive Lebesgue measure (`0 < volume E`) and admits finite-order
Taylor approximations at every point of `E`, then `f` vanishes to infinite order at
some cluster point `x₀ ∈ E`. -/
theorem theorem_A_positive_measure_flatness_1D
    {f : ℝ → ℝ} {E : Set ℝ} (hpos : 0 < volume E) (hvan : ∀ x ∈ E, f x = 0)
    (htaylor : ∀ x₀ ∈ E, ∀ N : ℕ, ∃ a : ℕ → ℝ, ∃ C > 0, ∃ r > 0, ∀ x : ℝ, |x - x₀| < r →
      |f x - ∑ k ∈ Finset.range N, a k * (x - x₀) ^ k| ≤ C * |x - x₀| ^ N) :
    ∃ x₀ ∈ E, VanishesToInfiniteOrder f x₀ := by
  obtain ⟨x₀, hx₀, hclust⟩ := AnalyticFocal.exists_clusterPt_of_volume_pos hpos
  exact ⟨x₀, hx₀, AnalyticFocal.vanishesToInfiniteOrder_of_clusterPt hvan hclust (htaylor x₀ hx₀)⟩

/-! ## Theorem B (`mainaverages`, L138–155; backed by `averagevariation` L3414 and `zeronorm` L3568) -/

/-- **Theorem B (`mainaverages`, L138–155), Part 1 — Variational limit & isometry characterization:**
Given dimension `n ≥ 4`, a nontrivial real inner-product space `H₁` (modeling `L²_0(N)`),
a real normed space `H₂` (modeling `L²_0(M)`), spherical averaging operators `T : ℝ → H₁ →L[ℝ] H₂`,
Laplace eigenvalue sequences `lamM lamN : ℕ → ℝ`, limiting variational values `bStar : ℕ → EReal`,
and the compactness/common-eigenfunction bridge hypotheses:
- `hlim`: `b_i(s) → b_i^*` as `s → 0`, `s ≠ 0` (represented in `EReal` so `∞` is allowed),
- `hlow`: `((max (lamM i) (lamN i) / n : ℝ) : EReal) ≤ bStar i` for every `i ≥ 1`,
- `heq_iso`: equality `bStar i = (lamM i / n : ℝ)` or `bStar i = (lamN i / n : ℝ)` at any `i ≥ 1`
  implies `IsMarkedIsometry`,
- `hiso_eq`: `IsMarkedIsometry` implies both equalities for every `i ≥ 1`,
we combine the proved index-1 norm identity `b₁(s) = (1 - ‖T s‖²) / s²` and the
variational characterization. -/
theorem theorem_B_mainaverages_variational
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (T : ℝ → H₁ →L[ℝ] H₂) (n : ℕ) (lamM lamN : ℕ → ℝ) (bStar : ℕ → EReal)
    (IsMarkedIsometry : Prop)
    (hlim : ∀ i ≥ 1, Tendsto (fun s : ℝ => (variationalValue T i s : EReal))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (bStar i)))
    (hlow : ∀ i ≥ 1, ((max (lamM i) (lamN i) / (n : ℝ) : ℝ) : EReal) ≤ bStar i)
    (heq_iso : (∃ i ≥ 1, bStar i = ((lamM i / (n : ℝ) : ℝ) : EReal) ∨
        bStar i = ((lamN i / (n : ℝ) : ℝ) : EReal)) → IsMarkedIsometry)
    (hiso_eq : IsMarkedIsometry → ∀ i ≥ 1,
      bStar i = ((lamM i / (n : ℝ) : ℝ) : EReal) ∧ bStar i = ((lamN i / (n : ℝ) : ℝ) : EReal)) :
    (∀ s : ℝ, s ≠ 0 → variationalValue T 1 s = (1 - ‖T s‖ ^ 2) / s ^ 2) ∧
    (∀ i ≥ 1, Tendsto (fun s : ℝ => (variationalValue T i s : EReal))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (bStar i)) ∧
      ((max (lamM i) (lamN i) / (n : ℝ) : ℝ) : EReal) ≤ bStar i) ∧
    ((∃ i ≥ 1, bStar i = ((lamM i / (n : ℝ) : ℝ) : EReal) ∨
        bStar i = ((lamN i / (n : ℝ) : ℝ) : EReal)) ↔ IsMarkedIsometry) := by
  refine ⟨fun s hs => BaseAverages.index_one_variational_identity T hs,
    fun i hi => ⟨hlim i hi, hlow i hi⟩, ⟨heq_iso, fun hiso => ⟨1, le_rfl, Or.inl (hiso_eq hiso 1 le_rfl).1⟩⟩⟩

/-- **Theorem B (`mainaverages`, L151–155) / Theorem `zeronorm` (L3568–3578), Part 2 — Shift-zero norm & global contraction:**
Given `t : ℝ → ℝ` (`t(s) = ‖T_s‖_{L²_0}`), the zero-shift sphere-isometry condition
`HasIsometricSphere : Prop`, the equivalence `t 0 = 1 ↔ HasIsometricSphere`, the
near-zero contraction when `¬ HasIsometricSphere`, and the away-from-zero contraction
from Theorem D, we deduce `∃ ρ_T < 1, ∀ s ∈ Icc (-T) T, t s ≤ ρ_T` for EVERY finite `T ≥ 0`! -/
theorem theorem_B_mainaverages_zeronorm
    {t : ℝ → ℝ} (HasIsometricSphere : Prop)
    (htle : ∀ s, t s ≤ 1)
    (ht0_iff : t 0 = 1 ↔ HasIsometricSphere)
    (hnear : ¬ HasIsometricSphere → ∃ δ > 0, ∃ ρ₀ < 1, ∀ s : ℝ, s ≠ 0 → |s| < δ → t s ≤ ρ₀)
    (haway : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ ρ < 1, ∀ s : ℝ, (s ∈ Icc a b ∨ s ∈ Icc (-b) (-a)) → t s ≤ ρ) :
    (t 0 = 1 ↔ HasIsometricSphere) ∧
    (¬ HasIsometricSphere → ∀ T : ℝ, 0 ≤ T → ∃ ρ_T < 1, ∀ s ∈ Icc (-T) T, t s ≤ ρ_T) := by
  refine ⟨ht0_iff, fun hno T hT => ?_⟩
  have ht0_lt : t 0 < 1 := lt_of_le_of_ne (htle 0) (fun h => hno (ht0_iff.mp h))
  exact BaseAverages.uniform_contraction_on_compact_shifts hT ht0_lt (hnear hno) haway

/-! ## Theorem C (`mainorder`, L164–180; backed by `zeroorder` L4078, `medianorder` L5047, `sharpsmooth` L5382) -/

/-- **Theorem C (`mainorder`, L164–180) — Exact order of the norm loss:**
Given `t : ℝ → ℝ`, variational values `b : ℕ → ℝ → ℝ` with `1 - t(s)² = s² b₁(s)` (`s ≠ 0`),
flat-point predicate `HasFlatPoint : Prop`, maximal finite vanishing order `l ≥ 1`,
real-analyticity and isometry predicates:
1. If there is no flat point and `b_i(s) ≍ |s|^(-2 / l)` for each `i ≥ 1`, then
   `1 - t(s)² ≍ |s|^(2 - 2 / l)` and `b_i(s) ≍ |s|^(-2 / l)` for every `i ≥ 1`.
2. If there is a flat point (so `c₀ |s|² ≤ 1 - t(s)²` and `1 - t(s)² ≤ C_j |s|^(2 - 2/j)`
   for every `j ≥ 2`), then `log (1 - t(s)²) / log |s| → 2` as `s → 0, s ≠ 0`.
3. For real analytic metrics, `HasFlatPoint → IsMarkedIsometry`. -/
theorem theorem_C_mainorder
    {t : ℝ → ℝ} {b : ℕ → ℝ → ℝ} {l : ℕ} (hl : 1 ≤ l)
    (HasFlatPoint IsRealAnalytic IsMarkedIsometry : Prop)
    (hrel : ∀ s : ℝ, s ≠ 0 → 1 - t s ^ 2 = s ^ 2 * b 1 s)
    (hnoflat_b : ¬ HasFlatPoint → ∀ i ≥ 1,
      ComparableAtZero (b i) (fun s => |s| ^ (-(2 : ℝ) / (l : ℝ))))
    (hflat_low : HasFlatPoint → ∃ c₀ > 0, ∃ δ₀ > 0,
      ∀ s : ℝ, s ≠ 0 → |s| < δ₀ → c₀ * |s| ^ 2 ≤ 1 - t s ^ 2)
    (hflat_up : HasFlatPoint → ∀ j : ℕ, 2 ≤ j → ∃ C_j > 0, ∃ δ_j > 0,
      ∀ s : ℝ, s ≠ 0 → |s| < δ_j → 1 - t s ^ 2 ≤ C_j * |s| ^ ((2 : ℝ) - 2 / (j : ℝ)))
    (hanal : IsRealAnalytic → HasFlatPoint → IsMarkedIsometry) :
    (¬ HasFlatPoint →
      ComparableAtZero (fun s => 1 - t s ^ 2) (fun s => |s| ^ ((2 : ℝ) - 2 / (l : ℝ))) ∧
      ∀ i ≥ 1, ComparableAtZero (b i) (fun s => |s| ^ (-(2 : ℝ) / (l : ℝ)))) ∧
    (HasFlatPoint →
      Tendsto (fun s : ℝ => Real.log (1 - t s ^ 2) / Real.log |s|)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 2)) ∧
    (IsRealAnalytic → HasFlatPoint → IsMarkedIsometry) := by
  refine ⟨fun hnf => ⟨(CollapseOrder.norm_loss_comparable_iff_variational hl hrel).mpr
      (hnoflat_b hnf 1 le_rfl), hnoflat_b hnf⟩,
    fun hf => ?_, hanal⟩
  obtain ⟨c₀, hc₀, δ₀, hδ₀, hlow⟩ := hflat_low hf
  exact CollapseOrder.flat_point_log_limit hc₀ hδ₀ hlow (hflat_up hf)

/-! ## Theorem D (`mainaway`, L185–193; backed by `baseaverage` L2645) -/

/-- **Theorem D (`mainaway`, L185–193) / Theorem `baseaverage` (L2645–2662):**
On a compact set `I ⊂ ℝ \ {0}`:
1. From the uniform iterated `L²` gap `‖T_s g‖^(2m) ≤ (1 - δ) ‖g‖^(2m)` (`m ≥ 1, 0 < δ < 1`),
   deduces a strict uniform contraction `ρ = (1 - δ)^(1 / (2 m)) < 1` with `‖T_s g‖ ≤ ρ ‖g‖`
   for all `s ∈ I` and mean-zero `g`.
2. In the real analytic setting, from uniform Sobolev smoothing `N (k + 1) (A r x) ≤ M k * N k x`
   and `L²` contraction `N 0 (A r x) ≤ ρ * N 0 x`, deduces exponential `H^{k γ}` decay
   `N k (K_j x) ≤ C_k * ρ^j * N 0 x` for every alternating product of length `j ≥ k`! -/
theorem theorem_D_mainaway
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (I : Set ℝ) (T : ℝ → H₁ →L[ℝ] H₂) {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hgap : ∀ s ∈ I, ∀ g : H₁, ‖T s g‖ ^ (2 * m) ≤ (1 - δ) * ‖g‖ ^ (2 * m))
    {H_sob : Type*} (N : ℕ → H_sob → ℝ) (A : ℕ → H_sob → H_sob) (M : ℕ → ℝ)
    (hNnn : ∀ k x, 0 ≤ N k x) (hMpos : ∀ k, 0 < M k)
    (hcontr_sob : ∀ r x, N 0 (A r x) ≤ (1 - δ) ^ ((1 : ℝ) / (2 * (m : ℝ))) * N 0 x)
    (hsmooth : ∀ k r x, N (k + 1) (A r x) ≤ M k * N k x) :
    let ρ := (1 - δ) ^ ((1 : ℝ) / (2 * (m : ℝ)))
    0 < ρ ∧ ρ < 1 ∧
    (∀ s ∈ I, ∀ g : H₁, ‖T s g‖ ≤ ρ * ‖g‖) ∧
    (∀ k : ℕ, ∃ C_k > 0, ∀ (j : ℕ) (x : H_sob), k ≤ j →
      N k ((List.range j).foldl (fun acc r => A r acc) x) ≤ C_k * ρ ^ j * N 0 x) := by
  intro ρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by linarith) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  refine ⟨hρ0, hρ1, fun s hs => (BaseAverages.contraction_of_iterated_gap (T s) hm hδ0 hδ1 (hgap s hs)).2,
    BaseAverages.alternating_product_sobolev_decay N A M hρ0 hρ1 hNnn hMpos hcontr_sob hsmooth⟩

/-! ## Theorem E (`mainpairing`, L228–238; backed by `polynomialpairing`, `singleperiod`, `twoshiftcost`) -/

/-- **Theorem E (`mainpairing`, L228–238) — All-shift pairing lower bound and sublevel length bound:**
Combines `Pairing.all_shift_pairing_lower_bound` (from `polynomialpairing` + `singleperiod` +
`uniformlagpower`) and `Pairing.two_shift_sublevel_measure` + `Pairing.two_shift_integral_lower_bound`
(from `twoshiftcost`):
1. `∃ c > 0, ∃ C > 0, ∀ s : ℝ, c * exp (-C * |s|) * D^(1 + P) ≤ J s`.
2. For every `T ≥ 1` and `ε ≥ 0`, with `a = a_0 * exp (-C_0 * T)`:
   `volume {s ∈ [-T, T] | J s ≤ ε * D} ≤ ENNReal.ofReal ((2 * T / a + 1) * (2 * √(ε / a³)))`. -/
theorem theorem_E_mainpairing
    {J lag : ℝ → ℝ} {D P c₀ C₁ c₂ a₀ C₀ : ℝ}
    (hD : 0 < D) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (ha₀ : 0 < a₀) (_hC₀ : 0 < C₀)
    (heven : ∀ s : ℝ, J (-s) = J s)
    (hzero : c₀ * D ^ (1 + P) ≤ J 0)
    (hperiod : ∀ s : ℝ, 0 < s → lag (2 * s) ≤ C₁ * s ^ 2 * Real.exp (C₁ * s) * J s)
    (hlag : ∀ s : ℝ, 0 < s → c₂ * (min 1 (2 * s)) ^ 2 * D ^ (1 + P) ≤ lag (2 * s))
    (htwoshift : ∀ T : ℝ, 1 ≤ T →
      let a := a₀ * Real.exp (-C₀ * T)
      ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |s - t| ≤ a →
        (1 / 2 : ℝ) * a ^ 3 * (s - t) ^ 2 * D ≤ J s + J t) :
    (∃ c > 0, ∃ C > 0, ∀ s : ℝ, c * Real.exp (-C * |s|) * D ^ (1 + P) ≤ J s) ∧
    (∀ T : ℝ, 1 ≤ T → ∀ ε : ℝ, 0 ≤ ε →
      let a := a₀ * Real.exp (-C₀ * T)
      volume { s ∈ Icc (-T) T | J s ≤ ε * D } ≤
        ENNReal.ofReal ((2 * T / a + 1) * (2 * Real.sqrt (ε / a ^ 3)))) := by
  have ⟨hc, hC, hall⟩ := Pairing.all_shift_pairing_lower_bound hD hc₀ hC₁ hc₂ heven hzero hperiod hlag
  refine ⟨⟨_, hc, _, hC, hall⟩, fun T hT ε hε => ?_⟩
  have ha : 0 < a₀ * Real.exp (-C₀ * T) := mul_pos ha₀ (Real.exp_pos _)
  exact Pairing.two_shift_sublevel_measure hT ha hD hε (htwoshift T hT)

/-! ## Theorem F (`maintrace`, L252–261; backed by `edgesupport` L8471 and `sectiongain` L9276) -/

/-- **Theorem F (`maintrace`, L252–261) — Exact support and reciprocal integrability of `P_s(0)`:**
For `d ≥ 3` and a nonisometric marking with `L > 0`:
Given the weight `w : ℝ → ℝ` on `(-L, L)` satisfying the edge-support lower bound
`c_w r_s² / (1 + |log r_s|) ≤ w s ≤ W`, the reciprocal integral bound
`∫_{-L+r}^{L-r} (w s)⁻¹ ds ≤ C₁ (1 + |log r|)`, the section-gain lower bound
`c₀ w s ^ (3 d) / (r_s + w s) ^ ((d - 1) / 2) ≤ P s` on `(-L, L)`, and
vanishing `P s = 0` for `|s| > L`:
1. `P s > 0` for every `|s| < L`;
2. `P s = 0` for every `|s| > L`;
3. `∫⁻ s in Ioo (-L) L, ENNReal.ofReal ((P s) ^ (-q)) < ⊤` for EVERY `0 < q < 4 / (11 d + 1)`! -/
theorem theorem_F_maintrace
    {d : ℕ} {L c_w W C₁ c₀ : ℝ} {w P : ℝ → ℝ}
    (hd : 3 ≤ d) (hL : 0 < L) (hcw : 0 < c_w) (hW : 0 < W) (hC₁ : 0 < C₁) (hc₀ : 0 < c₀)
    (hw_meas : AEMeasurable (fun s => ENNReal.ofReal (w s)⁻¹) (volume.restrict (Ioo (-L) L)))
    (hw_bounds : ∀ s ∈ Ioo (-L) L,
      let r_s := min 1 (L - |s|)
      c_w * r_s ^ 2 / (1 + |Real.log r_s|) ≤ w s ∧ w s ≤ W)
    (hint : ∀ r : ℝ, 0 < r → r < min 1 L →
      IntegrableOn (fun s => (w s)⁻¹) (Ioo (-L + r) (L - r)) volume ∧
      (∫ s in Ioo (-L + r) (L - r), (w s)⁻¹) ≤ C₁ * (1 + |Real.log r|))
    (hP_in : ∀ s ∈ Ioo (-L) L,
      let r_s := min 1 (L - |s|)
      c₀ * w s ^ (3 * d) / (r_s + w s) ^ (((d - 1 : ℕ) : ℝ) / 2) ≤ P s)
    (hP_out : ∀ s : ℝ, L < |s| → P s = 0) :
    (∀ s : ℝ, |s| < L → 0 < P s) ∧
    (∀ s : ℝ, L < |s| → P s = 0) ∧
    (∀ q : ℝ, 0 < q → q < (4 : ℝ) / (11 * (d : ℝ) + 1) →
      ∫⁻ s in Ioo (-L) L, ENNReal.ofReal ((P s) ^ (-q)) < ⊤) := by
  refine ⟨fun s hs => ?_, hP_out, fun q hq0 hq =>
    SpectralTrace.sectionGain_reciprocal_integrable hd hL hcw hW hC₁ hc₀ hq0 hq
      hw_meas hw_bounds hint hP_in⟩
  have hsI : s ∈ Ioo (-L) L := abs_lt.mp hs
  set r_s : ℝ := min 1 (L - |s|)
  have hr0 : 0 < r_s := lt_min zero_lt_one (by linarith)
  have hden : 0 < 1 + |Real.log r_s| := by linarith [abs_nonneg (Real.log r_s)]
  have hw0 : 0 < w s := lt_of_lt_of_le (by positivity) (hw_bounds s hsI).1
  have hpos : 0 < c₀ * w s ^ (3 * d) / (r_s + w s) ^ (((d - 1 : ℕ) : ℝ) / 2) :=
    div_pos (mul_pos hc₀ (pow_pos hw0 _)) (Real.rpow_pos_of_pos (by positivity) _)
  exact lt_of_lt_of_le hpos (hP_in s hsI)

/-! ## Theorem G (`mainlaplace`, L275–287; backed by `basesquare` L20125) -/

/-- **Theorem G (`mainlaplace`, L275–287) / Theorem `basesquare` (L20125–20332):**
1. **Nonisometric lower bound:** Given a closed interval `I ⊆ [a, b]` on which the
   product heat trace satisfies the pair lower bound
   `c₁ V_Y D t^(-1/2) log(1/t) ≤ H_s(t)` (`0 < t ≤ t₀`) and Li–Yau doubling
   `H_s(t/2) ≤ C_LY H_s(t)` (`0 < t ≤ 1`), proves explicit `c₂ > 0` and `R₀ > 0`
   such that for all `s ∈ I`, `R ≥ R₀`, and frequency squares `S ⊇ {λ_j ≤ R ∧ μ_l ≤ R}`,
   `c₂ V_Y D R log R ≤ ∑ p ∈ S, w_s(p.1, p.2)`.
2. **Marked isometry upper bound:** On any compact interval `I_pos` of positive shifts
   where the immersion trace inequality holds uniformly with constant `C_iso ≥ 0`,
   proves `E_s(R) ≤ (C_iso * √3) * R` for all `s ∈ I_pos` and `R ≥ 1`. -/
theorem theorem_G_mainlaplace
    {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ) (mu : ι₂ → ℝ)
    (w : ℝ → ι₁ → ι₂ → ℝ) {V_Y D c₁ C_LY t₀ : ℝ} {I : Set ℝ}
    (hV : 0 < V_Y) (hD : 0 < D) (hc₁ : 0 < c₁) (hLY : 1 ≤ C_LY) (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1)
    (hw : ∀ s ∈ I, ∀ j l, 0 ≤ w s j l)
    (hsum : ∀ s ∈ I, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p : ι₁ × ι₂ => Real.exp (-t * (lam p.1 ^ 2 + mu p.2 ^ 2)) * w s p.1 p.2))
    (hheat : ∀ s ∈ I, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      c₁ * V_Y * D * t ^ (-(1 / 2 : ℝ)) * Real.log (1 / t) ≤ heatCorrelationTrace lam mu (w s) t)
    (hdoubling : ∀ s ∈ I, ∀ t : ℝ, 0 < t → t ≤ 1 →
      heatCorrelationTrace lam mu (w s) (t / 2) ≤ C_LY * heatCorrelationTrace lam mu (w s) t) :
    ∃ c₂ > 0, ∃ R₀ > 0, ∀ s ∈ I, ∀ (R : ℝ) (S : Finset (ι₁ × ι₂)), R₀ ≤ R →
      (∀ p : ι₁ × ι₂, lam p.1 ≤ R → mu p.2 ≤ R → p ∈ S) →
      c₂ * V_Y * D * R * Real.log R ≤ ∑ p ∈ S, w s p.1 p.2 := by
  set B := max 1 (2 * Real.log (2 * C_LY))
  set c₂ := c₁ / (2 * Real.sqrt B)
  set R₀ := max (Real.sqrt (B / t₀)) (max 2 B)
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₂pos : 0 < c₂ := div_pos hc₁ (mul_pos two_pos (Real.sqrt_pos.mpr hBpos))
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le two_pos (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨c₂, hc₂pos, R₀, hR₀pos, fun s hs R S hR hS => ?_⟩
  exact (Laplace.basesquare_lower_from_heat lam mu (w s) hV hD hc₁ hLY ht₀ ht₀1
    (hw s hs) (hsum s hs) (hheat s hs) (hdoubling s hs)).2.2 R S hR hS

/-- **Theorem G (`mainlaplace`), marked isometry `O(R)` upper bound:**
uniformly over a compact interval `I_pos` of positive shifts where the immersion
trace inequality holds with constant `C_iso ≥ 0`. -/
theorem theorem_G_mainlaplace_isometry_upper
    {ι₁ ι₂ : Type*} (lam : ι₁ → ℝ) (mu : ι₂ → ℝ) (a : ℝ → ι₁ × ι₂ → ℝ)
    {I_pos : Set ℝ} {C_iso : ℝ} (hC : 0 ≤ C_iso)
    (himm : ∀ s ∈ I_pos, ∀ (R : ℝ) (S : Finset (ι₁ × ι₂)), 1 ≤ R →
      (∀ p ∈ S, |lam p.1| ≤ R ∧ |mu p.2| ≤ R) →
      ∃ M_sq : ℝ, (∑ p ∈ S, a s p ^ 2) ^ 2 ≤ M_sq ∧
        M_sq ≤ C_iso * Real.sqrt (∑ p ∈ S, a s p ^ 2) *
          Real.sqrt (∑ p ∈ S, (1 + lam p.1 ^ 2 + mu p.2 ^ 2) * a s p ^ 2)) :
    ∀ s ∈ I_pos, ∀ (R : ℝ) (S : Finset (ι₁ × ι₂)), 1 ≤ R →
      (∀ p ∈ S, |lam p.1| ≤ R ∧ |mu p.2| ≤ R) →
      ∑ p ∈ S, a s p ^ 2 ≤ (C_iso * Real.sqrt 3) * R := by
  intro s hs R S hR hS
  obtain ⟨M_sq, hCS, htr⟩ := himm s hs R S hR hS
  exact Laplace.basesquare_isometry_upper S lam mu (a s) hC hR hS hCS htr

end AnalyticConjugacy.Paper
