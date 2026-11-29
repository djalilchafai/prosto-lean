import ProSto.Gaussian.SourceSphereEquatorialConcentration
import ProSto.Gaussian.SourceGaussianThinShell

/-! Quantified readings of the footnote in lines 293–303 of the Gaussian chapter.
The spherical and log-concave inequalities are propositions. The elementary
implication from the squared-radius estimate to the radius estimate is proved. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ProSto.Gaussian

noncomputable section

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The metric enlargement form of spherical isoperimetry. The cap has the
same normalized area as the given subset. Chord distance on the unit sphere
is a strictly increasing function of angular distance on [0,π]. -/
def SphericalCapIsoperimetry : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (A : Set (Space n)), MeasurableSet A →
    A ⊆ Metric.sphere 0 1 → ∀ (u : Space n), ‖u‖ = 1 → ∀ a : ℝ,
    let cap := {z : Space n | ‖z‖ = 1 ∧ a ≤ inner ℝ u z}
    let σ := sphereGaussianUnitSurfaceLaw (Space n)
    0 < σ A → σ A < 1 → σ A = σ cap → ∀ r : ℝ, 0 < r → σ (Metric.thickening r cap) ≤ σ (Metric.thickening r A)

/-- Log concavity as the multiplicative Brunn–Minkowski inequality on every
pair of compact subsets of Euclidean space. -/
def IsLogConcaveEuclideanLaw {n : ℕ} (μ : Measure (Space n)) : Prop :=
  ∀ (A B : Set (Space n)), IsCompact A → IsCompact B →
    ∀ t : ℝ, 0 < t → t < 1 →
      μ A ^ (1-t) * μ B ^ t ≤ μ (Set.image2 (fun x y => (1-t) • x + t • y) A B)

/-- Zero coordinate means, finite second moments and identity covariance. -/
def IsIsotropicEuclideanLaw {n : ℕ} (μ : Measure (Space n)) : Prop :=
  (∀ i : Fin n, MemLp (fun x : Space n => x i) 2 μ ∧ (∫ x, x i ∂μ) = 0) ∧
    ∀ i j : Fin n, (∫ x, x i * x j ∂μ) = if i = j then 1 else 0

/-- The uniform thin-shell theorem of Klartag and Lehec, as an open
formalization target. The same constant must serve every dimension and law. -/
def IsotropicLogConcaveThinShell : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (Space n)), IsProbabilityMeasure μ →
    IsLogConcaveEuclideanLaw μ → IsIsotropicEuclideanLaw μ →
    Integrable (fun x => (‖x‖ - Real.sqrt n)^2) μ ∧
      (∫ x, (‖x‖ - Real.sqrt n)^2 ∂μ) ≤ C

/-- The later Chen–Klartag squared-radius estimate, recorded independently
of the footnote's qualitative assertion and with no claim to a proof here. -/
def SharpIsotropicLogConcaveSquaredRadius : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (Space n)), IsProbabilityMeasure μ →
    IsLogConcaveEuclideanLaw μ → IsIsotropicEuclideanLaw μ →
    Integrable (fun x => (‖x‖^2 - n)^2) μ ∧ (∫ x, (‖x‖^2 - n)^2 ∂μ) ≤ 8*n

theorem isotropic_squared_radius_mean {n : ℕ} {μ : Measure (Space n)}
    (hi : IsIsotropicEuclideanLaw μ) : (∫ x, ‖x‖^2 ∂μ) = n := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have hmem (i : Fin n) : Integrable (fun x : Space n => (x i)^2) μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mp (hi.1 i).1
  rw [integral_finsetSum _ (fun i _ => hmem i)]
  simp [sq,hi.2]

/-- A squared-radius estimate controls the literal radial second moment,
before invoking any geometric or log-concavity theorem. -/
theorem radius_moment_le_of_squared_radius {n : ℕ} (hn : 0 < n) (μ : Measure (Space n))
    (hm : Integrable (fun x => (‖x‖^2 - n)^2) μ) :
    Integrable (fun x => (‖x‖ - Real.sqrt n)^2) μ ∧
      (∫ x, (‖x‖ - Real.sqrt n)^2 ∂μ) ≤ (∫ x, (‖x‖^2 - n)^2 ∂μ) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have bound (x : Space n) :
      (‖x‖ - Real.sqrt n)^2 ≤ (‖x‖^2 - n)^2 / n := by
    apply (le_div_iff₀ hn').mpr
    have hs := Real.sq_sqrt hn'.le
    have diff : ‖x‖^2 - n = (‖x‖ - Real.sqrt n) * (‖x‖ + Real.sqrt n) := by nlinarith
    rw [diff,mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x‖,mul_nonneg (norm_nonneg x) (Real.sqrt_nonneg (n:ℝ))]) (sq_nonneg _)
  have hu := hm.div_const (n:ℝ)
  have hi : Integrable (fun x : Space n => (‖x‖ - Real.sqrt n)^2) μ :=
    hu.mono' (by fun_prop) (ae_of_all _ fun x => by simpa using bound x)
  exact ⟨hi,(integral_mono hi hu bound).trans_eq (integral_div _ _)⟩

/-- An unconditional absolute second-moment estimate for the standard Gaussian
case of the footnote. -/
theorem standard_gaussian_absolute_shell_second_moment (n : ℕ) (hn : 0 < n) :
    let μ := stdGaussian (Space n)
    Integrable (fun x => (‖x‖ - Real.sqrt n)^2) μ ∧
      (∫ x, (‖x‖ - Real.sqrt n)^2 ∂μ) ≤ 2 := by
  intro μ
  let P := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let S := fun z : Fin n → ℝ => ∑ i, z i ^ 2
  have h₂ : MemLp (fun u : ℝ => u^2) 2 (gaussianReal 0 1) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa [← pow_mul] using gaussianExerciseMoments_integrable 0 1 4
  have hv : Var[fun u : ℝ => u^2;gaussianReal 0 1] = 2 := by
    have h2 := wick_gaussianReal_even_moment 1 1
    have h4 := wick_gaussianReal_even_moment 1 2
    norm_num [Nat.doubleFactorial] at h2 h4
    rw [variance_eq_sub h₂]
    simp only [Pi.pow_apply,←pow_mul]
    norm_num [h2,h4]
  have hs : MemLp S 2 P := memLp_finsetSum _ (fun i _ =>
    h₂.comp_measurePreserving (measurePreserving_eval _ i))
  have hmean : (∫ z, S z ∂P) = n := by
    rw [←integral_id_chiSquareLaw,chiSquareLaw_eq_product_sum_squares,
      integral_map hs.aemeasurable (by fun_prop)]
  have hvar : Var[S;P] = 2*n := by
    have h := variance_sum_pi (ι := Fin n) (fun _ => h₂)
    rw [show S = ∑ i : Fin n, (fun z : Fin n → ℝ => z i^2) by
      funext z; simp [S,Finset.sum_apply]]
    simpa [P,hv,mul_comm] using h
  have he (z : Fin n → ℝ) : ‖WithLp.toLp 2 z‖^2 = S z := by simp [S,EuclideanSpace.real_norm_sq_eq]
  have hInt : Integrable (fun x : Space n => (‖x‖^2 - n)^2) μ := by
    dsimp only [μ]
    rw [←map_pi_eq_stdGaussian,integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def,Pi.sub_apply,he] using (hs.sub (memLp_const (n:ℝ))).integrable_sq
  have hEq : (∫ x : Space n, (‖x‖^2 - n)^2 ∂μ) = 2*n := by
    dsimp only [μ]
    rw [←map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
    simp only [he]
    rw [variance_eq_integral hs.aemeasurable,hmean] at hvar
    exact hvar
  obtain ⟨hI,hB⟩ := radius_moment_le_of_squared_radius hn μ hInt
  refine ⟨hI,hB.trans_eq ?_⟩
  rw [hEq]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne' : (n:ℝ)≠0)

theorem sharp_squared_radius_implies_thin_shell
    (h : SharpIsotropicLogConcaveSquaredRadius) : IsotropicLogConcaveThinShell := by
  refine ⟨8,by norm_num,fun n hn μ hprob hl hi => ?_⟩
  obtain ⟨hm,hb⟩ := h n hn μ hprob hl hi
  obtain ⟨hs,hle⟩ := radius_moment_le_of_squared_radius hn μ hm
  exact ⟨hs,hle.trans ((div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr hb)⟩

end
end ProSto.Gaussian
