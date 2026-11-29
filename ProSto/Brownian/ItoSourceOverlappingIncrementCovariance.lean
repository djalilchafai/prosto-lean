import ProSto.Brownian.ItoSourceIncrementOrthogonality

/-! Actual covariance of overlapping adapted Brownian increments, with
unbounded L2 past coefficients. Only original filtered Brownian inputs are
used; common-interval covariance and disjoint orthogonality are already
proved elementary interfaces. No fourth moments of coefficients occur. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def itoSourceWeightedIncrement {Ω : Type*} {d : ℕ} (B : ℝ≥0 → Ω → Fin d → ℝ)
    (j : Fin d) (U : Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  U ω*(B t ω j-B s ω j)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma itoSourceWeightedIncrement_memLp (hB : IsSourceFilteredBrownianFromStart d P F B)
    (j : Fin d) {s t : ℝ≥0} (hst : s≤t) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P) :
    MemLp (itoSourceWeightedIncrement B j U s t) 2 P :=
  itoSource_random_increment_memLp hB hst j hU hU2

lemma itoSource_same_start_ordered_covariance
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s t v : ℝ≥0} (hst : s≤t) (htv : t≤v) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F s] V) (hV2 : MemLp V 2 P) :
    (∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V s v ω ∂P)=
      ((t : ℝ)-(s : ℝ))*∫ ω, U ω*V ω ∂P := by
  have hX := itoSourceWeightedIncrement_memLp hB j hst hU hU2
  have hY := itoSourceWeightedIncrement_memLp hB j hst hV hV2
  have hZ := itoSourceWeightedIncrement_memLp hB j htv (hV.mono (F.mono hst) le_rfl) hV2
  have hzero := (itoSource_disjoint_random_increment_orthogonal hB hst le_rfl htv j
    hU hU2 (hV.mono (F.mono hst) le_rfl) hV2).2
  have hsame := itoSource_same_interval_covariance hB hst j hU hU2 hV hV2
  change (∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V t v ω ∂P)=0 at hzero
  change (∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V s t ω ∂P)=
    ((t : ℝ)-(s : ℝ))*∫ ω, U ω*V ω ∂P at hsame
  calc
    _ = ∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V s t ω+
        itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V t v ω ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [itoSourceWeightedIncrement]
      ring
    _ = (∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V s t ω ∂P)+
        ∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V t v ω ∂P :=
      integral_add (hX.integrable_mul hY) (hX.integrable_mul hZ)
    _ = _ := by rw [hsame,hzero,add_zero]

lemma itoSource_same_start_covariance
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s t v : ℝ≥0} (hst : s≤t) (hsv : s≤v) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F s] V) (hV2 : MemLp V 2 P) :
    (∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V s v ω ∂P)=
      (((min t v : ℝ≥0) : ℝ)-(s : ℝ))*∫ ω, U ω*V ω ∂P := by
  rcases le_total t v with htv | hvt
  · simpa only [min_eq_left htv] using itoSource_same_start_ordered_covariance hB j hst htv hU hU2 hV hV2
  · have he := itoSource_same_start_ordered_covariance hB j hsv hvt hV hV2 hU hU2
    simpa only [min_eq_right hvt,mul_comm] using he

lemma itoSource_ordered_start_covariance
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s t u v : ℝ≥0} (hst : s≤t) (hsu : s≤u) (huv : u≤v) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F u] V) (hV2 : MemLp V 2 P) :
    (∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V u v ω ∂P)=
      (((min t v-max s u : ℝ≥0) : ℝ))*∫ ω, U ω*V ω ∂P := by
  by_cases htu : t≤u
  · have he := (itoSource_disjoint_random_increment_orthogonal hB hst htu huv j hU hU2 hV hV2).2
    have hz : (min t v : ℝ≥0)≤ max s u := (min_le_left _ _).trans (htu.trans (le_max_right _ _))
    simpa only [itoSourceWeightedIncrement,tsub_eq_zero_of_le hz,NNReal.coe_zero,zero_mul] using he
  · have hut : u≤t := le_of_not_ge htu
    have hUf : Measurable[F u] U := hU.mono (F.mono hsu) le_rfl
    have hX := itoSourceWeightedIncrement_memLp hB j hsu hU hU2
    have hY := itoSourceWeightedIncrement_memLp hB j hut hUf hU2
    have hZ := itoSourceWeightedIncrement_memLp hB j huv hV hV2
    have hzero := (itoSource_disjoint_random_increment_orthogonal hB hsu le_rfl huv j hU hU2 hV hV2).2
    have hsame := itoSource_same_start_covariance hB j hut huv hUf hU2 hV hV2
    change (∫ ω, itoSourceWeightedIncrement B j U s u ω * itoSourceWeightedIncrement B j V u v ω ∂P)=0 at hzero
    have huMin : u≤ min t v := le_min hut huv
    calc
      _ = ∫ ω, itoSourceWeightedIncrement B j U s u ω * itoSourceWeightedIncrement B j V u v ω+
          itoSourceWeightedIncrement B j U u t ω * itoSourceWeightedIncrement B j V u v ω ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        dsimp [itoSourceWeightedIncrement]
        ring
      _ = (∫ ω, itoSourceWeightedIncrement B j U s u ω * itoSourceWeightedIncrement B j V u v ω ∂P)+
          ∫ ω, itoSourceWeightedIncrement B j U u t ω * itoSourceWeightedIncrement B j V u v ω ∂P :=
        integral_add (hX.integrable_mul hZ) (hY.integrable_mul hZ)
      _ = _ := by rw [hzero,zero_add,hsame,max_eq_right hsu,NNReal.coe_sub huMin]

/-- Arbitrary overlapping deterministic intervals and original past L2
coefficients: the covariance is exactly the actual overlap length. -/
theorem itoSource_overlapping_increment_covariance
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    {s t u v : ℝ≥0} (hst : s≤t) (huv : u≤v) {U V : Ω → ℝ}
    (hU : Measurable[F s] U) (hU2 : MemLp U 2 P)
    (hV : Measurable[F u] V) (hV2 : MemLp V 2 P) :
    (∫ ω, itoSourceWeightedIncrement B j U s t ω * itoSourceWeightedIncrement B j V u v ω ∂P)=
      (((min t v-max s u : ℝ≥0) : ℝ))*∫ ω, U ω*V ω ∂P := by
  rcases le_total s u with hsu | hus
  · exact itoSource_ordered_start_covariance hB j hst hsu huv hU hU2 hV hV2
  · have he := itoSource_ordered_start_covariance hB j huv hus hst hV hV2 hU hU2
    simpa only [min_comm,max_comm,mul_comm] using he

end
end ProSto.Brownian
