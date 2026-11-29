import ProSto.Martingales.SimpleWalkAEStartVersions

/-! The source simple-walk martingale representation from an AE-zero start.
The original raw natural filtration is retained. Only the centered walk's
smaller raw filtration is used internally, with derived adapted versions;
M₀ is concluded constant AE, not pointwise on exceptional histories. -/
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem simpleWalkAEStart_martingale_subfiltration_version (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F G : Filtration ℕ mΩ) (hle : ∀ n,G n≤F n) (M J : ℕ → Ω → ℝ)
    (hM : Martingale M F μ) (hJ : StronglyAdapted G J) (he : ∀ n,J n =ᵐ[μ] M n) :
    Martingale J G μ := by
  refine ⟨hJ,fun i j hij => ?_⟩
  have hJi : Integrable (J i) μ := (hM.integrable i).congr (he i).symm
  calc
    μ[J j | G i] =ᵐ[μ] μ[M j | G i] := condExp_congr_ae (he j)
    _ =ᵐ[μ] μ[μ[M j | F i] | G i] := (condExp_condExp_of_le (hle i) (F.le i)).symm
    _ =ᵐ[μ] μ[M i | G i] := condExp_congr_ae (hM.condExp_ae_eq hij)
    _ =ᵐ[μ] μ[J i | G i] := condExp_congr_ae (he i).symm
    _ =ᵐ[μ] J i := Filter.Eventually.of_forall fun ω => congrFun
      (condExp_of_stronglyMeasurable (G.le i) (hJ i) hJi) ω

theorem martrepr_ae_zero_full_source_lemma (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ n,Measurable (X n)) (hzero : X 0 =ᵐ[μ] 0)
    (hind : iIndepFun (fun n ω => X (n+1) ω-X n ω) μ)
    (hlaw : ∀ n,HasLaw (fun ω => X (n+1) ω-X n ω) simpleWalkSymmetricIncrementLaw μ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M (Filtration.natural X (fun n => (hX n).stronglyMeasurable)) μ) :
    ∃ (H : ℕ → Ω → ℝ) (c : ℝ),H 0=0 ∧
      (∀ n,StronglyMeasurable[Filtration.natural X (fun n => (hX n).stronglyMeasurable) n] (H (n+1))) ∧
      (M 0 =ᵐ[μ] fun _ => c) ∧
      (∀ n,(fun ω => M n ω-M 0 ω) =ᵐ[μ]
        fun ω => ∑ k ∈ Finset.range n,H (k+1) ω*(X (k+1) ω-X k ω)) := by
  let Y := simpleWalkAEStartCentered X
  have hY : ∀ n,Measurable (Y n) := simpleWalkAEStartCentered_measurable X hX
  have hYzero : Y 0=0 := by ext ω;simp [Y,simpleWalkAEStartCentered]
  have hinc : (fun n ω => Y (n+1) ω-Y n ω)=(fun n ω => X (n+1) ω-X n ω) := by
    ext n ω
    dsimp [Y,simpleWalkAEStartCentered]
    ring
  obtain ⟨J,hJ,he⟩ := simpleWalkAEStart_adapted_version μ X hX hzero M hM.stronglyAdapted
  have hJm : Martingale J (Filtration.natural Y (fun n => (hY n).stronglyMeasurable)) μ :=
    simpleWalkAEStart_martingale_subfiltration_version μ _ _ (simpleWalkAEStart_filtration_le X hX) M J hM hJ he
  obtain ⟨H,c,hH0,hHp,hc,hr⟩ := simpleWalk_martingale_full_source_representation μ Y hY hYzero
    (by rw [hinc];exact hind) (fun n => by have hh := congrFun hinc n;rw [hh];exact hlaw n) J hJm
  refine ⟨H,c,hH0,fun n => (hHp n).mono (simpleWalkAEStart_filtration_le X hX n),?_,?_⟩
  · exact (he 0).symm.trans (Filter.Eventually.of_forall hc)
  · intro n
    filter_upwards [he n,he 0,hr n] with ω hn h0 hr
    rw [hn,h0] at hr
    exact hr.trans (Finset.sum_congr rfl (fun k hk => by
      change H (k+1) ω*(Y (k+1) ω-Y k ω)=_
      rw [congrFun (congrFun hinc k) ω]))

end ProSto.Martingales
