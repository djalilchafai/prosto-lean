import ProSto.Brownian.BmcovDirectCharacterization
import ProSto.Brownian.BmcovReverseCharacterization
import ProSto.Brownian.SourceGaussianIncrementIndependence
import ProSto.Brownian.SourceScalarSpaceTimeScaling
import ProSto.Brownian.BrownianFiniteIncrementReconstruction

/-! The Gaussian/minimum-kernel characterization with scalar source increment
hypotheses, the original finite partial-sum reconstruction, and each equality
in the forward covariance display and the reverse ordered-index calculation. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)

theorem source_scalar_brownian_iff_gaussian_centered_min
    (hm : ∀ t, Measurable (X t)) (hz : ∀ᵐ ω ∂P, X 0 ω=0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ((∀ n : ℕ, ∀ u : Fin (n+1) → ℝ≥0, u 0=0 → StrictMono u →
      iIndepFun (fun i : Fin n => fun ω => X (u i.succ) ω-X (u i.castSucc) ω) P) ∧
      ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => X t ω-X s ω) (gaussianReal 0 (t-s)) P) ↔
    IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P=0) ∧
      ∀ s t, ∫ ω, X s ω*X t ω ∂P=min (s:ℝ) (t:ℝ) := by
  constructor
  · rintro ⟨hi,hl⟩
    have hL (r : ℝ≥0) : HasLaw (X r) (gaussianReal 0 r) P := by
      have h := hl 0 r bot_le
      rw [tsub_zero] at h
      exact h.congr (hz.mono fun ω h0 => by simp [h0])
    exact gaussian_centered_min_second_moment_of_isBrownianReal
      (show IsBrownianReal X P from ⟨(source_strict_zero_grids_hasIndepIncrements P X hm hc hi).isPreBrownianReal_of_hasLaw hL,hc⟩)
  · rintro ⟨hg,hmean,hmin⟩
    have hB := isBrownianReal_of_gaussian_centered_min_second_moment X hg hmean hmin hc
    refine ⟨fun n u _ hu => hB.hasIndepIncrements n u hu.monotone,?_⟩
    intro s t hst
    have hv : nndist (t:ℝ) (s:ℝ)=t-s := by
      apply NNReal.eq
      rw [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤t from hst)),NNReal.coe_sub hst]
    convert hB.hasLaw_sub t s using 1
    congr 1
    exact hv.symm

theorem source_scalar_brownian_grid_reconstruction (hB : IsBrownianReal X P)
    {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu0 : u 0=0) (hu : Monotone u) :
    let D := fun (i : Fin n) ω => X (u i.succ) ω-X (u i.castSucc) ω
    iIndepFun D P ∧ (∀ i, HasLaw (D i) (gaussianReal 0 (u i.succ-u i.castSucc)) P) ∧
    HasGaussianLaw (fun ω i => D i ω) P ∧
    (∀ᵐ ω ∂P, ∀ i, Fin.partialSum (fun j => D j ω) i=X (u i) ω) ∧
    HasGaussianLaw (fun ω (i : Fin n) => X (u i.succ) ω) P := by
  obtain ⟨hg,hmean,hmin⟩ := gaussian_centered_min_second_moment_of_isBrownianReal hB
  obtain ⟨hi,hl⟩ := gaussian_min_kernel_independent_increment_laws hg hmean hmin u hu
  have hG := (gaussian_successive_increment_vector_centered hg hmean u).1
  have hsum : ∀ᵐ ω ∂P, ∀ i, Fin.partialSum (fun j : Fin n => X (u j.succ) ω-X (u j.castSucc) ω) i=X (u i) ω := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0 i
    simpa only [hu0,h0,sub_zero] using congrFun (brownian_partialSum_increments (fun j => X (u j) ω)) i
  let S (i : Fin (n+1)) : (Fin n → ℝ) →L[ℝ] ℝ :=
    Fin.inductionOn i 0 fun j prev => prev + ContinuousLinearMap.proj j
  have hS (i : Fin (n+1)) (z : Fin n → ℝ) : S i z=Fin.partialSum z i := by
    induction i using Fin.inductionOn with
    | zero => rfl
    | succ j ih => change S j.castSucc z+z j=_; rw [ih,Fin.partialSum_succ]
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i => S i.succ
  refine ⟨hi,hl,hG,hsum,?_⟩
  apply (hG.map_fun L).congr
  filter_upwards [hsum] with ω hω
  funext i
  exact (hS i.succ _).trans (hω i.succ)

theorem source_scalar_brownian_mixed_moment_display (hB : IsBrownianReal X P)
    (s t : ℝ≥0) (hst : s≤t) :
    (∫ ω, X s ω*X t ω ∂P) = (∫ ω, X s ω*(X t ω-X s ω) ∂P)+(∫ ω, (X s ω)^2 ∂P) ∧
    (∫ ω, X s ω*(X t ω-X s ω) ∂P)=0 ∧
    (∫ ω, (X s ω)^2 ∂P)=(s:ℝ) ∧ (∫ ω, X s ω*X t ω ∂P)=min (s:ℝ) (t:ℝ) := by
  obtain ⟨hg,hmean,hmin⟩ := gaussian_centered_min_second_moment_of_isBrownianReal hB
  have hL (r) := (hg.hasGaussianLaw_eval r).memLp_two
  have hsub : (fun ω => X s ω*(X t ω-X s ω))=(fun ω => X s ω*X t ω-X s ω*X s ω) :=
    funext fun ω => mul_sub _ _ _
  have horth : (∫ ω, X s ω*(X t ω-X s ω) ∂P)=0 := by
    have hprod (r q) : Integrable (fun ω => X r ω*X q ω) P := (hL r).integrable_mul (hL q)
    rw [hsub,integral_sub (hprod s t) (hprod s s),hmin,hmin,
      min_self,min_eq_left (show (s:ℝ)≤t from hst),sub_self]
  have hs : (∫ ω, (X s ω)^2 ∂P)=(s:ℝ) := by simpa only [pow_two,min_self] using hmin s s
  exact ⟨by rw [hmin,horth,hs,zero_add,min_eq_left (show (s:ℝ)≤t from hst)],horth,hs,hmin s t⟩

theorem source_scalar_ordered_four_min {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : Monotone u)
    (i j : Fin n) (hij : i≤j) :
    min (u i.succ:ℝ) (u j.succ)+min (u i.castSucc:ℝ) (u j.castSucc)
      -min (u i.succ:ℝ) (u j.castSucc)-min (u i.castSucc:ℝ) (u j.succ) =
      (u i.succ:ℝ)+(u i.castSucc:ℝ)-min (u i.succ:ℝ) (u j.castSucc)-(u i.castSucc:ℝ) := by
  have h1 : (u i.succ:ℝ) ≤ u j.succ := hu (Fin.succ_le_succ_iff.mpr hij)
  have h2 : (u i.castSucc:ℝ) ≤ u j.castSucc := hu (Fin.castSucc_le_castSucc_iff.mpr hij)
  have h3 : (u i.castSucc:ℝ) ≤ u j.succ := hu ((Fin.castSucc_le_succ i).trans (Fin.succ_le_succ_iff.mpr hij))
  rw [min_eq_left h1,min_eq_left h2,min_eq_left h3]

end ProSto.Brownian
