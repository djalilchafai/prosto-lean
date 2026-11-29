import ProSto.Conditioning.SourceSphereSameCLatitudeLimit
import ProSto.Conditioning.SourceSphereSameCLongitudeMoment
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Latitude bands and longitude wedges shrink to the same null circle. For the
uniform law on the sphere the two conditional expectations of the same bounded
continuous function have limits 1/2 and 2/3. Weak compactness then gives two
different limiting probability laws along a common sequence of shrinking radii. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Conditioning.SphereSameCLimits

open SphereSameCLatitude

private abbrev B := sourceSphere3Repair3LatitudeNeighborhood
private abbrev W := sourceSphere3Repair3LongitudeNeighborhood
private abbrev r := sourceSphere3LatitudeRadius

private theorem r_pos (n : ℕ) : 0 < r n := by
  unfold r sourceSphere3LatitudeRadius
  positivity

private theorem r_antitone : Antitone r := by
  intro n m h
  unfold r sourceSphere3LatitudeRadius
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 2

private theorem bands_antitone : Antitone B := fun _ _ h _ hx => le_trans hx (r_antitone h)

private theorem wedges_antitone : Antitone W := fun _ _ h x hx =>
  le_trans hx (mul_le_mul_of_nonneg_right (r_antitone h) (abs_nonneg (x.1.ofLp 0)))

private theorem wedges_measurable (n : ℕ) : MeasurableSet (W n) := by
  apply measurableSet_le <;> fun_prop

private theorem wedge_normal_bound (n : ℕ) (x : S) (hx : x ∈ W n) : |x.1.ofLp 2| ≤ r n := by
  have hsum := coordSq_sum x
  have hle : |x.1.ofLp 0| ≤ 1 := by
    dsimp only [coordSq] at hsum
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.1.ofLp 1), sq_nonneg (x.1.ofLp 2)]
  exact le_trans hx (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (r_pos n).le)

/-- A bound for each aperture of the longitude wedge. -/
theorem longitude_gap_bounds (n : ℕ) :
    0 ≤ 2/3 - sourceSphere3Repair3LongitudeConditionalExpectation n ∧
    2/3 - sourceSphere3Repair3LongitudeConditionalExpectation n ≤ sourceSphere3LatitudeRadius n ^ 2 := by
  have hm := (SphereSameCLongitude.wedge_conditional_y_sq n).1
  have hsum := integral_sq_sum (W n)
  have hy := SphereSameCLongitude.wedge_y_sq_integral n
  have hz := normal_moment_bounds (W n) (wedges_measurable n) (r n) (wedge_normal_bound n)
  change (∫ x in W n, coordSq 1 x ∂P) = (P (W n)).toReal/3 at hy
  rw [hy] at hsum
  have hid : 2/3 - (∫ x in W n, coordSq 0 x ∂P) / (P (W n)).toReal =
      (∫ x in W n, coordSq 2 x ∂P) / (P (W n)).toReal := by
    field_simp [hm.ne']
    linarith
  change 0 ≤ 2/3 - (∫ x in W n, coordSq 0 x ∂P) / (P (W n)).toReal ∧
      2/3 - (∫ x in W n, coordSq 0 x ∂P) / (P (W n)).toReal ≤ _
  rw [hid]
  exact ⟨div_nonneg hz.1 hm.le, (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using hz.2)⟩

theorem longitude_conditionalExpectation_tendsto_two_thirds :
    Tendsto sourceSphere3Repair3LongitudeConditionalExpectation atTop (𝓝 (2/3:ℝ)) := by
  have hr : Tendsto (fun n => r n ^ 2) atTop (𝓝 (0:ℝ)) := by
    simpa using sourceSphere3LatitudeRadius_tendsto_zero.pow 2
  have hg := squeeze_zero (fun n => (longitude_gap_bounds n).1)
    (fun n => (longitude_gap_bounds n).2) hr
  have hc : Tendsto (fun _ : ℕ => (2/3:ℝ)) atTop (𝓝 (2/3)) := tendsto_const_nhds
  simpa only [sub_sub_cancel, sub_zero] using hc.sub hg

theorem greatCircle_null : P sourceSphere3Repair3GreatCircle = 0 := by
  rw [sourceSphere3UniformProbability_apply]
  change _ * ((volume : Measure E).toSphere) sourceSphere3Equator = 0
  rw [sourceSphere3_equator_has_zero_toSphere_measure, mul_zero]

def eventLaw (A : Set S) (h : 0 < P A) : ProbabilityMeasure S :=
  ⟨cond P A, cond_isProbabilityMeasure h.ne'⟩

def latitudeLaw (n : ℕ) : ProbabilityMeasure S := eventLaw (B n) (sourceSphere3Repair3LatitudeNeighborhood_has_positive_probability n)
def longitudeLaw (n : ℕ) : ProbabilityMeasure S := eventLaw (W n) (sourceSphere3Repair3LongitudeNeighborhood_has_positive_probability n)

/-- If a sphere-valued random variable on another space has the uniform law,
pushing its event-conditioned measure forward gives this same conditional law. -/
theorem map_conditional_law {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    (X : Ω → S) (hX : Measurable X) (hlaw : M.map X = P)
    {A : Set S} (hA : MeasurableSet A) (hpos : 0 < P A) :
    (ProbabilityTheory.cond M (X ⁻¹' A)).map X = (eventLaw A hpos : Measure S) := by
  change _ = ProbabilityTheory.cond P A
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hX.aemeasurable,
    ← Measure.restrict_map hX hA, ← Measure.map_apply hX hA, hlaw]

private def test : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨coordSq 0, by unfold coordSq; fun_prop⟩

private theorem cond_test (A : Set S) (h : 0 < P A) :
    (∫ x, test x ∂(eventLaw A h : Measure S)) = sourceSphere3EventConditionalExpectation A := by
  change (∫ x, coordSq 0 x ∂(cond P A)) = _
  rw [ProbabilityTheory.cond, integral_smul_measure]
  change _ * _ = _ / _
  rw [div_eq_mul_inv, ENNReal.toReal_inv, mul_comm]
  rfl

private theorem weak_moment {Q : ℕ → ProbabilityMeasure S} {μ : ProbabilityMeasure S}
    {t : ℝ} (hQ : Tendsto (fun n => ∫ x, test x ∂(Q n : Measure S)) atTop (𝓝 t))
    {k : ℕ → ℕ} (hk : StrictMono k) (hμ : Tendsto (Q ∘ k) atTop (𝓝 μ)) :
    (∫ x, test x ∂(μ : Measure S)) = t :=
  tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) test)
    (hQ.comp hk.tendsto_atTop)

private theorem lat_test : Tendsto (fun n => ∫ x, test x ∂(latitudeLaw n : Measure S))
    atTop (𝓝 (1/2:ℝ)) := by
  simp_rw [latitudeLaw, cond_test]
  exact latitude_conditionalExpectation_tendsto_half

private theorem lon_test : Tendsto (fun n => ∫ x, test x ∂(longitudeLaw n : Measure S))
    atTop (𝓝 (2/3:ℝ)) := by
  simp_rw [longitudeLaw, cond_test]
  exact longitude_conditionalExpectation_tendsto_two_thirds

/-- The two full conditional-expectation sequences for the original coordinate
square, expressed as integrals against the event-conditioned probability laws. -/
theorem same_circle_conditional_moment_limits :
    Tendsto (fun n => ∫ x, (x.1.ofLp 0)^2 ∂(latitudeLaw n : Measure S)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n => ∫ x, (x.1.ofLp 0)^2 ∂(longitudeLaw n : Measure S)) atTop (𝓝 (2/3:ℝ)) :=
  ⟨lat_test, lon_test⟩

private def zTest : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨coordSq 2, by unfold coordSq; fun_prop⟩

private theorem limit_on_circle (A : ℕ → Set S) (hpos : ∀ n, 0 < P (A n))
    (hA : ∀ n, MeasurableSet (A n)) (hthin : ∀ n x, x ∈ A n → |x.1.ofLp 2| ≤ r n)
    {k : ℕ → ℕ} (hk : StrictMono k) {μ : ProbabilityMeasure S}
    (hμ : Tendsto (fun n => eventLaw (A (k n)) (hpos _)) atTop (𝓝 μ)) :
    (μ : Measure S) sourceSphere3Repair3GreatCircle = 1 := by
  have hz (n : ℕ) : 0 ≤ (∫ x, zTest x ∂(eventLaw (A n) (hpos n) : Measure S)) ∧
      (∫ x, zTest x ∂(eventLaw (A n) (hpos n) : Measure S)) ≤ r n ^ 2 := by
    have hm := ENNReal.toReal_pos (hpos n).ne' (measure_lt_top _ _).ne
    have h := normal_moment_bounds _ (hA n) _ (hthin n)
    have he : (∫ x, zTest x ∂(eventLaw (A n) (hpos n) : Measure S)) =
        (∫ x in A n, coordSq 2 x ∂P) / (P (A n)).toReal := by
      change (∫ x, coordSq 2 x ∂(ProbabilityTheory.cond P (A n))) = _
      rw [ProbabilityTheory.cond, integral_smul_measure]
      change _ * _ = _ / _
      rw [div_eq_mul_inv, ENNReal.toReal_inv, mul_comm]
    rw [he]
    exact ⟨div_nonneg h.1 hm.le, (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using h.2)⟩
  have hr : Tendsto (fun n => r n ^ 2) atTop (𝓝 (0:ℝ)) := by
    simpa using sourceSphere3LatitudeRadius_tendsto_zero.pow 2
  have halt := (squeeze_zero (fun n => (hz n).1) (fun n => (hz n).2) hr).comp hk.tendsto_atTop
  have hi : (∫ x, zTest x ∂(μ : Measure S)) = 0 := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ zTest) halt
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun x => zTest x)
    (fun x => sq_nonneg _) (BoundedContinuousFunction.integrable _ _)).mp hi
  have hfull : sourceSphere3Repair3GreatCircle =ᵐ[(μ : Measure S)] univ := by
    filter_upwards [hae] with x hx
    change (x.1.ofLp 2 = 0) = True
    change (x.1.ofLp 2)^2 = 0 at hx
    simp [pow_eq_zero_iff'.mp hx |>.1]
  rw [measure_congr hfull, measure_univ]

/-- The entire original sequences already distinguish the test function, so
they cannot have a common weak limit. -/
theorem no_common_weak_limit : ¬ ∃ μ : ProbabilityMeasure S,
    Tendsto latitudeLaw atTop (𝓝 μ) ∧ Tendsto longitudeLaw atTop (𝓝 μ) := by
  rintro ⟨μ,hl,hw⟩
  have h1 := weak_moment lat_test strictMono_id hl
  have h2 := weak_moment lon_test strictMono_id hw
  linarith

/-- Along a common strictly increasing choice of radii indices the two
positive-probability neighborhood families still shrink to exactly the same
great circle. Their actual conditional probability laws converge weakly to
different measures, separated by the continuous bounded test x₀². -/
theorem exists_distinct_weak_limits :
    ∃ (k : ℕ → ℕ) (μ ν : ProbabilityMeasure S), StrictMono k ∧
      Antitone (sourceSphere3Repair3LatitudeNeighborhood ∘ k) ∧
      Antitone (sourceSphere3Repair3LongitudeNeighborhood ∘ k) ∧
      (⋂ n, sourceSphere3Repair3LatitudeNeighborhood (k n)) = sourceSphere3Repair3GreatCircle ∧
      (⋂ n, sourceSphere3Repair3LongitudeNeighborhood (k n)) = sourceSphere3Repair3GreatCircle ∧
      P sourceSphere3Repair3GreatCircle = 0 ∧
      (∀ n, 0 < P (sourceSphere3Repair3LatitudeNeighborhood (k n)) ∧
        0 < P (sourceSphere3Repair3LongitudeNeighborhood (k n))) ∧
      Tendsto (latitudeLaw ∘ k) atTop (𝓝 μ) ∧ Tendsto (longitudeLaw ∘ k) atTop (𝓝 ν) ∧
      (μ : Measure S) sourceSphere3Repair3GreatCircle = 1 ∧
      (ν : Measure S) sourceSphere3Repair3GreatCircle = 1 ∧
      (∫ x, (x.1.ofLp 0)^2 ∂(μ : Measure S)) = 1/2 ∧
      (∫ x, (x.1.ofLp 0)^2 ∂(ν : Measure S)) = 2/3 ∧ μ ≠ ν := by
  obtain ⟨p,k,hk,hp⟩ := CompactSpace.tendsto_subseq (fun n => (latitudeLaw n, longitudeLaw n))
  have hμ : Tendsto (latitudeLaw ∘ k) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hν : Tendsto (longitudeLaw ∘ k) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  have h1 := weak_moment lat_test hk hμ
  have h2 := weak_moment lon_test hk hν
  refine ⟨k,p.1,p.2,hk,bands_antitone.comp_monotone hk.monotone,
    wedges_antitone.comp_monotone hk.monotone,
    (bands_antitone.iInter_comp_tendsto_atTop hk.tendsto_atTop).trans sourceSphere3Repair3Latitude_iInter,
    (wedges_antitone.iInter_comp_tendsto_atTop hk.tendsto_atTop).trans sourceSphere3Repair3Longitude_iInter,
    greatCircle_null, fun n => ⟨sourceSphere3Repair3LatitudeNeighborhood_has_positive_probability _,
      sourceSphere3Repair3LongitudeNeighborhood_has_positive_probability _⟩,hμ,hν,?_,?_,h1,h2,?_⟩
  · apply limit_on_circle B sourceSphere3Repair3LatitudeNeighborhood_has_positive_probability _ _ hk hμ
    · intro n
      change MeasurableSet ((fun x : S => |x.1.ofLp 2|) ⁻¹' Iic _)
      exact measurableSet_Iic.preimage (by fun_prop)
    · exact fun _ _ hx => hx
  · exact limit_on_circle W sourceSphere3Repair3LongitudeNeighborhood_has_positive_probability
      wedges_measurable wedge_normal_bound hk hν
  · intro heq
    rw [heq] at h1
    linarith

end ProSto.Conditioning.SphereSameCLimits
