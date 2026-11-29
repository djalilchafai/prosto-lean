import ProSto.Brownian.BmdmFullSourceTheorem
import ProSto.Martingales.ContinuousLocalIntrinsicBracketActualQV
import ProSto.Martingales.ContinuousLocalSourceDeterministicStop

/-! Polarized continuous brackets of the actual coordinates on the supplied filtration. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Martingales
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsSourceFilteredBrownianFromStart.centered_original
    (hB : IsSourceFilteredBrownianFromStart d P F B) :
    IsSourceFilteredBrownianFromStart d P F (fun t ω => B t ω-B 0 ω) := by
  have he (s t : ℝ≥0) : (fun ω => (B t ω-B 0 ω)-(B s ω-B 0 ω)) = fun ω => B t ω-B s ω := by
    funext ω; abel
  exact ⟨fun t => (hB.adapted t).sub ((hB.adapted 0).mono (F.mono bot_le) le_rfl),
    hB.continuous_ae.mono (fun ω h => h.sub continuous_const),
    fun s t h => (he s t) ▸ hB.increment_law s t h,
    fun s t h => (he s t) ▸ hB.increment_indep s t h⟩

theorem IsSourceFilteredBrownianFromStart.two_coordinate_bracket
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j k : Fin d)
    (hj : MemLp (fun ω => B 0 ω j) 2 P) (hk : MemLp (fun ω => B 0 ω k) 2 P) (a b : ℝ) :
    let M := fun t ω => a*B t ω j+b*B t ω k
    let c := a^2+b^2+2*a*b*(if j=k then (1:ℝ) else 0)
    let A := fun (t : ℝ≥0) (_ : Ω) => (t:ℝ)*c
    IsSourceContinuousBracket F P M A ∧ IsSourceContinuousQuadraticVariation F P M A := by
  let M := fun t ω => a*B t ω j+b*B t ω k
  let D := fun t ω => B t ω-B 0 ω
  let c := a^2+b^2+2*a*b*(if j=k then (1:ℝ) else 0)
  have hD : IsSourceFilteredBrownianFromStart d P F D := hB.centered_original
  have h0 (i : Fin d) : MemLp (fun ω => D 0 ω i) 2 P := by simp [D]
  have hprod (i l : Fin d) := hD.compensated_product_martingale i l (h0 i) (h0 l)
  have hM : Martingale M F P := (Martingale.smul a (hB.coordinate_martingale j (hj.integrable (by norm_num)))).add
    (Martingale.smul b (hB.coordinate_martingale k (hk.integrable (by norm_num))))
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := hB.continuous_ae.mono fun ω hh =>
    ((continuous_const.mul ((continuous_apply j).comp hh)).add
      (continuous_const.mul ((continuous_apply k).comp hh)))
  have hc : 0 ≤ c := by
    by_cases h : j=k
    · simp only [c,h,ite_true,mul_one]; nlinarith [sq_nonneg (a+b)]
    · simp only [c,ite_eq_right h,mul_zero,add_zero]; positivity
  have hSq : Martingale (fun t ω => (M t ω-M 0 ω)^2-(t:ℝ)*c) F P := by
    convert ((Martingale.smul (a^2) (hprod j j)).add (Martingale.smul (b^2) (hprod k k))).add
      (Martingale.smul (2*a*b) (hprod j k)) using 1
    funext t ω
    simp only [M,c,D,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,ite_true,mul_one]
    ring
  have hA : IsSourceContinuousBracket F P M (fun t _ => (t:ℝ)*c) :=
    ⟨continuousSourceMartingale_isLocal hM hcont,fun _ => stronglyMeasurable_const,
      ae_of_all _ fun _ => NNReal.continuous_coe.mul continuous_const,
      ae_of_all _ fun _ => by simp,
      ae_of_all _ fun _ _ _ ht => mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc,
      continuousSourceMartingale_isLocal hSq (hcont.mono fun ω hh =>
        ((hh.sub continuous_const).pow 2).sub (NNReal.continuous_coe.mul continuous_const))⟩
  exact ⟨hA,continuousLocal_intrinsicBracket_actualQV P F M _ hA⟩

/-- For any intrinsic brackets of the sum and difference of two coordinates,
their polarization yields t times the Kronecker delta, simultaneously in t. -/
theorem brownian_coordinate_predictable_covariation
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j k : Fin d)
    (hj : MemLp (fun ω => B 0 ω j) 2 P) (hk : MemLp (fun ω => B 0 ω k) 2 P) :
    let S := fun t ω => B t ω j+B t ω k
    let D := fun t ω => B t ω j-B t ω k
    ∃ A C : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P S A ∧ IsSourceContinuousBracket F P D C ∧
      IsSourceContinuousQuadraticVariation F P S A ∧ IsSourceContinuousQuadraticVariation F P D C ∧
      (∀ t ω, (A t ω-C t ω)/4 = (t:ℝ)*(if j=k then 1 else 0)) ∧
      ∀ A' C' : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P S A' →
        IsSourceContinuousBracket F P D C' → ∀ᵐ ω ∂P, ∀ t, (A' t ω-C' t ω)/4 = (t:ℝ)*(if j=k then 1 else 0) := by
  let e : ℝ := if j=k then 1 else 0
  let A := fun (t:ℝ≥0) (_:Ω) => (t:ℝ)*(2+2*e)
  let C := fun (t:ℝ≥0) (_:Ω) => (t:ℝ)*(2-2*e)
  let S := fun t ω => B t ω j+B t ω k
  let D := fun t ω => B t ω j-B t ω k
  have hS : IsSourceContinuousBracket F P S A ∧ IsSourceContinuousQuadraticVariation F P S A := by
    simpa only [S,A,e,one_mul,one_pow,mul_one,show (1:ℝ)+1=2 by norm_num]
      using hB.two_coordinate_bracket j k hj hk 1 1
  have hD : IsSourceContinuousBracket F P D C ∧ IsSourceContinuousQuadraticVariation F P D C := by
    convert hB.two_coordinate_bracket j k hj hk 1 (-1) using 2 <;>
      first | (funext t ω; by_cases h : j=k <;> simp [D,C,e,h] <;> ring_nf <;> simp) | congr 1
  have he (t : ℝ≥0) (ω : Ω) : (A t ω-C t ω)/4 = (t:ℝ)*e := by dsimp [A,C];ring
  refine ⟨A,C,hS.1,hD.1,hS.2,hD.2,he,?_⟩
  intro A' C' hA' hC'
  filter_upwards [continuousLocal_intrinsicBracket_unique P F S A' A hA' hS.1,
    continuousLocal_intrinsicBracket_unique P F D C' C hC' hD.1] with ω ha hc t
  rw [ha t,hc t]
  exact he t ω

end ProSto.Brownian
