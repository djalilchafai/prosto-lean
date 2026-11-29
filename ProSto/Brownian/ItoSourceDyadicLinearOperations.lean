import ProSto.Brownian.ItoSourceDyadicLpElements

/-! Actual linear operations on dyadic elementary inputs use derived common
refinements. Their time and stochastic L2 classes satisfy the same linear
identities; no mesh-alignment or target-linearity contract is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

def commonDifference (a b : ItoSourceDyadicElement P F T) : ItoSourceDyadicElement P F T where
  level := a.level+b.level
  coefficient := fun i ω => a.coefficient (i/2^b.level) ω-b.coefficient (i/2^a.level) ω
  measurable := by
    intro i
    have ha := (a.measurable (i/2^b.level)).mono
      (F.mono (itoSourceDyadic_refined_past T a.level b.level i)) le_rfl
    have hb := (b.measurable (i/2^a.level)).mono
      (F.mono (itoSourceDyadic_refined_past T b.level a.level i)) le_rfl
    rw [Nat.add_comm b.level a.level] at hb
    exact ha.sub hb
  memLp := fun i => (a.memLp _).sub (b.memLp _)

lemma commonDifference_integrand (a b : ItoSourceDyadicElement P F T) (p : ℝ × Ω) :
    (a.commonDifference b).integrand p=a.integrand p-b.integrand p := by
  change itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T (a.level+b.level))
    (fun i ω => a.coefficient (i/2^b.level) ω-b.coefficient (i/2^a.level) ω)
    (2^(a.level+b.level)) p.1 p.2=_
  rw [itoSourceElementaryCadlagIntegrand_sub,← itoSourceDyadicIntegrand_refinement]
  have hb := itoSourceDyadicIntegrand_refinement T b.coefficient b.level a.level p.1 p.2
  rw [Nat.add_comm b.level a.level] at hb
  rw [← hb]
  rfl

lemma commonDifference_timeLp (a b : ItoSourceDyadicElement P F T) :
    (a.commonDifference b).timeLp=a.timeLp-b.timeLp := by
  apply Lp.ext
  have hd := (a.commonDifference b).integrand_memLp.coeFn_toLp
  have ha := a.integrand_memLp.coeFn_toLp
  have hb := b.integrand_memLp.coeFn_toLp
  have hs := Lp.coeFn_sub a.timeLp b.timeLp
  filter_upwards [hd,ha,hb,hs] with p hd ha hb hs
  change (a.commonDifference b).timeLp p=(a.timeLp-b.timeLp) p
  rw [hs]
  change (a.commonDifference b).timeLp p=a.timeLp p-b.timeLp p
  exact hd.trans ((a.commonDifference_integrand b p).trans (congrArg₂ (fun x y : ℝ => x-y) ha.symm hb.symm))

variable {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma commonDifference_sum (a b : ItoSourceDyadicElement P F T) (j : Fin d) (ω : Ω) :
    (a.commonDifference b).sum (B := B) j ω=a.sum (B := B) j ω-b.sum (B := B) j ω := by
  change itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T (a.level+b.level))
    (fun i ω => a.coefficient (i/2^b.level) ω-b.coefficient (i/2^a.level) ω)
    (2^(a.level+b.level)) ω=_
  rw [itoSourceElementarySum_sub,← itoSourceDyadicSum_refinement]
  have hb := itoSourceDyadicSum_refinement (fun t ω => B t ω j) T b.coefficient b.level a.level ω
  rw [Nat.add_comm b.level a.level] at hb
  rw [← hb]
  rfl

lemma commonDifference_integralLp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a b : ItoSourceDyadicElement P F T) :
    (a.commonDifference b).integralLp hB j=a.integralLp hB j-b.integralLp hB j := by
  apply Lp.ext
  have hd := ((a.commonDifference b).sum_memLp hB j).coeFn_toLp
  have ha := (a.sum_memLp hB j).coeFn_toLp
  have hb := (b.sum_memLp hB j).coeFn_toLp
  have hs := Lp.coeFn_sub (a.integralLp hB j) (b.integralLp hB j)
  filter_upwards [hd,ha,hb,hs] with ω hd ha hb hs
  change (a.commonDifference b).integralLp hB j ω=(a.integralLp hB j-b.integralLp hB j) ω
  rw [hs]
  change (a.commonDifference b).integralLp hB j ω=a.integralLp hB j ω-b.integralLp hB j ω
  exact hd.trans ((a.commonDifference_sum b j ω).trans (congrArg₂ (fun x y : ℝ => x-y) ha.symm hb.symm))

def scale (r : ℝ) (a : ItoSourceDyadicElement P F T) : ItoSourceDyadicElement P F T where
  level := a.level
  coefficient := fun i ω => r*a.coefficient i ω
  measurable := fun i => (a.measurable i).const_mul r
  memLp := fun i => (a.memLp i).const_mul r

lemma scale_integrand (r : ℝ) (a : ItoSourceDyadicElement P F T) (p : ℝ × Ω) :
    (a.scale r).integrand p=r*a.integrand p := by
  classical
  unfold integrand itoSourceElementaryCadlagIntegrand
  change (∑ i ∈ Finset.range (2^a.level), if p.1 ∈ Ico (itoSourceDyadicGrid T a.level i : ℝ)
    (itoSourceDyadicGrid T a.level (i+1) : ℝ) then r*a.coefficient i p.2 else 0)=_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

lemma scale_sum (r : ℝ) (a : ItoSourceDyadicElement P F T) (j : Fin d) (ω : Ω) :
    (a.scale r).sum (B := B) j ω=r*a.sum (B := B) j ω := by
  unfold sum itoSourceElementarySum
  change (∑ i ∈ Finset.range (2^a.level), r*a.coefficient i ω*
    (B (itoSourceDyadicGrid T a.level (i+1)) ω j-B (itoSourceDyadicGrid T a.level i) ω j))=_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma scale_timeLp (r : ℝ) (a : ItoSourceDyadicElement P F T) :
    (a.scale r).timeLp=r • a.timeLp := by
  apply Lp.ext
  have hs := (a.scale r).integrand_memLp.coeFn_toLp
  have ha := a.integrand_memLp.coeFn_toLp
  have hr := Lp.coeFn_smul r a.timeLp
  filter_upwards [hs,ha,hr] with p hs ha hr
  change (a.scale r).timeLp p=(r • a.timeLp) p
  rw [hr]
  change (a.scale r).timeLp p=r*a.timeLp p
  exact hs.trans ((scale_integrand r a p).trans (congrArg (fun x : ℝ => r*x) ha.symm))

lemma scale_integralLp (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (r : ℝ) (a : ItoSourceDyadicElement P F T) :
    (a.scale r).integralLp hB j=r • a.integralLp hB j := by
  apply Lp.ext
  have hs := ((a.scale r).sum_memLp hB j).coeFn_toLp
  have ha := (a.sum_memLp hB j).coeFn_toLp
  have hr := Lp.coeFn_smul r (a.integralLp hB j)
  filter_upwards [hs,ha,hr] with ω hs ha hr
  change (a.scale r).integralLp hB j ω=(r • a.integralLp hB j) ω
  rw [hr]
  change (a.scale r).integralLp hB j ω=r*a.integralLp hB j ω
  exact hs.trans ((scale_sum r a j ω).trans (congrArg (fun x : ℝ => r*x) ha.symm))

end ItoSourceDyadicElement
end
end ProSto.Brownian
