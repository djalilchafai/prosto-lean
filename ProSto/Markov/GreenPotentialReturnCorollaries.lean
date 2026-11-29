import ProSto.Markov.InfiniteVisitsStrongMarkov

/-!
# Green-potential corollaries of the first-hit identity

Source: `ch-markov.tex`, `MarkovGH` (ii), proof lines 776–783, and the
corollaries immediately following that proof through the note after (iii).
The strong-Markov/path-law identity is consumed as an explicit source
interface from `GreenPotentialFirstHit`; this file performs only the diagonal
split and ENNReal algebra justified under the stated finiteness conditions.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The diagonal Green potential is its time-zero contribution plus the
positive-time Green potential. -/
theorem kernelGreenPotential_diag_eq_one_add_star
    {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (y : E) :
    kernelGreenPotential K y y = 1 + kernelGreenPotentialStar K y y := by
  have h := kernelLaplaceGreenPotential_diag_eq_one_add_star K 0 y
  simpa [kernelLaplaceGreenPotential, kernelLaplaceGreenPotentialStar,
    laplaceWeight, kernelGreenPotential, kernelGreenPotentialStar] using h

/-- The source identity with the diagonal potential split explicitly. -/
theorem kernelGreenPotentialStar_eq_one_add_diagonal_mul_returnProbability
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hFirst : IsFirstHitFamily T) (hStrong : StrongMarkovAtFirstHit P T)
    (x y : E) :
    kernelGreenPotentialStar K x y =
      (1 + kernelGreenPotentialStar K y y) * returnProbability P T x y := by
  rw [kernelGreenPotentialStar_eq_kernelGreenPotential_mul_hitProbability
    K P T hMarginal hFirst hStrong x y,
    kernelGreenPotential_diag_eq_one_add_star K y]
  rfl

/-- The first-hit factor is bounded by one under a probability path law. -/
theorem returnProbability_le_one
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ)
    (hProb : ∀ x, IsProbabilityMeasure (P x)) (x y : E) :
    returnProbability P T x y ≤ 1 := by
  unfold returnProbability
  calc
    P x (firstHitAtYEvent (T y) y) ≤ P x Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := (hProb x).measure_univ

/-- If the diagonal positive-time potential is finite, then all positive-time
potentials into `y` are finite. -/
theorem kernelGreenPotentialStar_ne_top_of_diagonal_ne_top
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hProb : ∀ x, IsProbabilityMeasure (P x))
    (hFirst : IsFirstHitFamily T) (hStrong : StrongMarkovAtFirstHit P T)
    (y x : E) (hdiag : kernelGreenPotentialStar K y y ≠ ⊤) :
    kernelGreenPotentialStar K x y ≠ ⊤ := by
  have hFactor := kernelGreenPotentialStar_eq_one_add_diagonal_mul_returnProbability
    K P T hMarginal hFirst hStrong x y
  have hρ := returnProbability_le_one P T hProb x y
  have hbound : kernelGreenPotentialStar K x y ≤
      1 + kernelGreenPotentialStar K y y := by
    calc
      kernelGreenPotentialStar K x y =
          (1 + kernelGreenPotentialStar K y y) * returnProbability P T x y := hFactor
      _ ≤ (1 + kernelGreenPotentialStar K y y) * 1 :=
        mul_le_mul_of_nonneg_left hρ (by simp)
      _ = 1 + kernelGreenPotentialStar K y y := by simp
  intro htop
  rw [htop] at hbound
  have hsumTop : 1 + kernelGreenPotentialStar K y y = ⊤ :=
    top_le_iff.mp hbound
  have hdiagTop : kernelGreenPotentialStar K y y = ⊤ := by
    rcases ENNReal.add_eq_top.mp hsumTop with hOne | hdiagTop
    · simp at hOne
    · exact hdiagTop
  exact hdiag hdiagTop

/-- Divide the source identity by the finite nonzero diagonal Green potential
`G(y,y)=1+G*(y,y)` to obtain the hitting-probability formula. -/
theorem returnProbability_eq_greenStar_div_one_add_diagonal
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hFirst : IsFirstHitFamily T) (hStrong : StrongMarkovAtFirstHit P T)
    (x y : E) (hdiag : kernelGreenPotentialStar K y y ≠ ⊤) :
    returnProbability P T x y =
      kernelGreenPotentialStar K x y / (1 + kernelGreenPotentialStar K y y) := by
  have hFactor := kernelGreenPotentialStar_eq_one_add_diagonal_mul_returnProbability
    K P T hMarginal hFirst hStrong x y
  have hdenTop : 1 + kernelGreenPotentialStar K y y ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨by simp, hdiag⟩
  have hdenNe : 1 + kernelGreenPotentialStar K y y ≠ 0 := by
    have hpos : (1 : ℝ≥0∞) ≤ 1 + kernelGreenPotentialStar K y y := le_add_right le_rfl
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) hpos)
  calc
    returnProbability P T x y =
        returnProbability P T x y * (1 + kernelGreenPotentialStar K y y) /
          (1 + kernelGreenPotentialStar K y y) := by
            symm
            exact ENNReal.mul_div_cancel_right hdenNe hdenTop
    _ = kernelGreenPotentialStar K x y / (1 + kernelGreenPotentialStar K y y) := by
          rw [mul_comm, hFactor]

/-- Rearranging the finite diagonal ratio gives the source formula
`G*(x,x)=ρ(x,x)/(1-ρ(x,x))` whenever `ρ(x,x)<1`. The course prints this
rearrangement with general `x,y`; the derived identity applies to the diagonal
case, where the denominator is the same Green potential. -/
theorem kernelGreenPotentialStar_eq_returnProbability_div_one_sub
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hProb : ∀ x, IsProbabilityMeasure (P x))
    (hFirst : IsFirstHitFamily T) (hStrong : StrongMarkovAtFirstHit P T)
    (x : E) (hdiag : kernelGreenPotentialStar K x x ≠ ⊤)
    (hρ : returnProbability P T x x < 1) :
    kernelGreenPotentialStar K x x =
      returnProbability P T x x / (1 - returnProbability P T x x) := by
  let g := kernelGreenPotentialStar K x x
  let ρ := returnProbability P T x x
  have hgTop : g ≠ ⊤ :=
    kernelGreenPotentialStar_ne_top_of_diagonal_ne_top K P T hMarginal hProb
      hFirst hStrong x x hdiag
  have hρLe : ρ ≤ 1 := returnProbability_le_one P T hProb x x
  have hρTop : ρ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hρLe ENNReal.one_lt_top)
  have hratio : ρ = g / (1 + kernelGreenPotentialStar K x x) := by
    simpa [g, ρ] using returnProbability_eq_greenStar_div_one_add_diagonal
      K P T hMarginal hFirst hStrong x x hdiag
  have hratioReal : ρ.toReal =
      g.toReal / (1 + g.toReal) := by
    have h := congrArg ENNReal.toReal hratio
    rw [ENNReal.toReal_div,
      ENNReal.toReal_add ENNReal.one_ne_top hgTop] at h
    simpa using h
  have hρReal : ρ.toReal < 1 :=
    (ENNReal.toReal_lt_toReal hρTop ENNReal.one_ne_top).2 hρ
  have htargetReal : g.toReal = ρ.toReal / (1 - ρ.toReal) := by
    have hdenG : (1 + g.toReal) ≠ 0 := by positivity
    have hEq : g.toReal = ρ.toReal * (1 + g.toReal) :=
      (div_eq_iff hdenG).mp hratioReal.symm
    have hdenρ : 1 - ρ.toReal ≠ 0 := ne_of_gt (sub_pos.mpr hρReal)
    apply (eq_div_iff hdenρ).2
    nlinarith [hEq]
  have hsub : (1 - ρ).toReal = 1 - ρ.toReal :=
    ENNReal.toReal_sub_of_le hρLe ENNReal.one_ne_top
  have hsubNe : 1 - ρ ≠ 0 := ne_of_gt (tsub_pos_iff_lt.mpr hρ)
  have hquotTop : ρ / (1 - ρ) ≠ ⊤ := ENNReal.div_ne_top hρTop hsubNe
  have hrealEq : g.toReal = (ρ / (1 - ρ)).toReal := by
    rw [ENNReal.toReal_div, hsub]
    exact htargetReal
  exact (ENNReal.toReal_eq_toReal_iff' hgTop hquotTop).mp hrealEq

/-- Under a finite diagonal potential, the self-return probability is strictly
below one; hence the source implication `ρ(x,x)=1 → G*(x,x)=∞` follows by
contraposition. The reverse implication is not inferred from ENNReal division
alone, since `∞ = ∞ * ρ` does not determine `ρ`. -/
theorem returnProbability_self_lt_one_of_diagonal_ne_top
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (hFirst : IsFirstHitFamily T) (hStrong : StrongMarkovAtFirstHit P T)
    (y : E) (hdiag : kernelGreenPotentialStar K y y ≠ ⊤) :
    returnProbability P T y y < 1 := by
  rw [returnProbability_eq_greenStar_div_one_add_diagonal
    K P T hMarginal hFirst hStrong y y hdiag]
  apply (ENNReal.div_lt_iff (Or.inl (by
    have hpos : (1 : ℝ≥0∞) ≤ 1 + kernelGreenPotentialStar K y y := le_add_right le_rfl
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hpos)))
    (Or.inl (ENNReal.add_ne_top.mpr ⟨by simp, hdiag⟩))).2
  have hlt := ENNReal.lt_add_right hdiag (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    (a := kernelGreenPotentialStar K y y)
  simpa [add_comm] using hlt

end ProSto.Markov
