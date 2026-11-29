import ProSto.Gaussian.DarmoisSkitovichCoefficientGroups
import ProSto.Gaussian.DarmoisSkitovichFiniteFormPolynomial

/-! Grouping repeated ratios in the actual local equation gives distinct
nonzero directions without strengthening the original coefficient assumptions.
Every group profile is classified locally by the proved finite-difference
argument. This stage does not assume a Gaussian output law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_group_profile_locally_continuous {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt (f i) t) (r : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt (darmoisSkitovichGroupProfile a b f r) t := by
  classical
  have hscaled (i : ι) : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt (fun s => f i (b i*s)) t := by
    have hc : Continuous (fun s : ℝ => b i*s) := by fun_prop
    have ht : Tendsto (fun s : ℝ => b i*s) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    filter_upwards [ht.eventually (hf i)] with t hti
    exact hti.comp hc.continuousAt
  filter_upwards [eventually_all.mpr hscaled] with t ht
  have hsum (s : Finset ι) : ContinuousAt (fun u => ∑ i ∈ s, f i (b i*u)) t := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) t)
    | @insert i s hi ih =>
        convert (ht i).add ih using 1
        ext u
        simp only [Finset.sum_insert hi]
        rfl
  exact hsum (darmoisSkitovichRatioFiber a b r)

theorem darmoisSkitovich_actual_group_profile_equation {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) :
    let f : ι → ℝ → ℝ := fun i => darmoisSkitovichLogModulus (P.map (X i))
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0),
      (∑ r : DarmoisSkitovichRatioIndex a b,
        darmoisSkitovichGroupProfile a b f r ((r:ℝ)*z.1+z.2)) =
      (∑ r : DarmoisSkitovichRatioIndex a b,
        darmoisSkitovichGroupProfile a b f r ((r:ℝ)*z.1)) +
      (∑ r : DarmoisSkitovichRatioIndex a b,
        darmoisSkitovichGroupProfile a b f r z.2) := by
  classical
  dsimp only
  let f : ι → ℝ → ℝ := fun i => darmoisSkitovichLogModulus (P.map (X i))
  filter_upwards [darmoisSkitovich_actual_common_support_log_equation P X hm hi a b hab]
    with z he
  have ha := darmoisSkitovich_group_profile_sum a b f z.1 0
  have hb := darmoisSkitovich_group_profile_sum a b f 0 z.2
  simp only [mul_zero,add_zero,zero_add] at ha hb
  rw [darmoisSkitovich_group_profile_sum,ha,hb]
  exact he

theorem darmoisSkitovich_actual_group_profile_polynomial {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) (r : DarmoisSkitovichRatioIndex a b) :
    ∃ d : ℕ, ∃ ε > 0, ∃ c : Fin (d+1) → ℝ, ∀ t : ℝ, |t| < ε →
      darmoisSkitovichGroupProfile a b
        (fun i => darmoisSkitovichLogModulus (P.map (X i))) r t =
          ∑ k, c k*t^(k:ℕ) := by
  classical
  letI (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).mpr inferInstance
  let f : ι → ℝ → ℝ := fun i => darmoisSkitovichLogModulus (P.map (X i))
  let g : DarmoisSkitovichRatioIndex a b → ℝ → ℝ :=
    fun q => darmoisSkitovichGroupProfile a b f q
  let F : ℝ → ℝ := fun s => ∑ q : DarmoisSkitovichRatioIndex a b, g q ((q:ℝ)*s)
  let G : ℝ → ℝ := fun t => ∑ q : DarmoisSkitovichRatioIndex a b, g q t
  apply darmoisSkitovich_finite_form_local_polynomial
    (fun q : DarmoisSkitovichRatioIndex a b => (q:ℝ)) (fun _ => 1) g F G r
    (darmoisSkitovich_ratio_ne_zero a b r) (by norm_num)
  · intro q hq
    simp only [mul_one,one_mul]
    apply sub_ne_zero.mpr
    intro he
    exact hq (Subtype.ext he.symm)
  · exact darmoisSkitovich_group_profile_locally_continuous a b f
      (fun i => darmoisSkitovichLogModulus_locally_continuous (P.map (X i))) r
  · filter_upwards [darmoisSkitovich_actual_group_profile_equation P X hm hi a b hab]
      with z hz
    simpa only [darmoisSkitovichArgument,one_mul,F,G,g,f] using hz

end ProSto.Gaussian
