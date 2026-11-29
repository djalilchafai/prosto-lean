import ProSto.Martingales.SourceThreeSuccessGame
import ProSto.Gaussian.RejectionSamplerSelectedMeasure
import ProSto.Markov.SourceDiscreteGeneratorSemigroup

/-! Disjoint blocks of independent tosses give an original-space geometric
upper bound for the time of the first overlapping triple. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

/-- Successive nonoverlapping blocks of iid observations have the product law
of the finite block laws, on the original sample space. -/
theorem source_iid_block_law {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure V) [IsProbabilityMeasure ν]
    (ξ : ℕ → Ω → V) (hm : ∀ k, Measurable (ξ k)) (hi : iIndepFun ξ P)
    (hl : ∀ k, HasLaw (ξ k) ν P) (N : ℕ) (hN : 0 < N) :
    HasLaw (fun ω k (j : Fin N) => ξ (N*k+j.val) ω)
      (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Fin N => ν))) P := by
  let idx := fun a : (k : ℕ) × Fin N => N*a.1+a.2.val
  have hinj : Function.Injective idx := by
    rintro ⟨k,i⟩ ⟨l,j⟩ he
    change N*k+i.val = N*l+j.val at he
    have hkl := congrArg (· / N) he
    simp only [Nat.mul_add_div hN,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt,Nat.add_zero] at hkl
    subst l
    obtain rfl : i=j := Fin.ext (Nat.add_left_cancel he)
    rfl
  have hraw := (hi.precomp hinj).hasLaw_infinitePi (fun a => hl (idx a))
    ((Measurable.of_eval (fun a => hm (idx a))).aemeasurable)
  refine ⟨(Measurable.of_eval fun k => Measurable.of_eval fun j : Fin N => hm (N*k+j.val)).aemeasurable,?_⟩
  change P.map ((MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin N) => V)) ∘
    (fun ω (a : (k : ℕ) × Fin N) => ξ (idx a) ω)) = _
  rw [←Measure.map_map (by fun_prop) (Measurable.of_eval (fun a => hm (idx a))),hraw.map_eq]
  exact Measure.infinitePi_map_piCurry (fun (_ : ℕ) (_ : Fin N) => ν)

theorem source_three_success_geometric_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k))
    (hi : iIndepFun ξ P) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hl : ∀ k, HasLaw (ξ k) (bernoulliMeasure 1 0 p) P) :
    let W := fun ω k (j : Fin 3) => ξ (3*k+j.val) ω
    let B := ({fun _ : Fin 3 => (1 : ℝ)} : Set (Fin 3 → ℝ))
    let J := fun ω => Gaussian.rejectionSamplerFirstTime B (W ω)
    let K := fun ω => Gaussian.rejectionSamplerIndex B (W ω)
    let T := threeSuccessTime ξ
    (∀ ω, ∀ k : ℕ, J ω = k ↔ (∀ j : Fin 3, ξ (3*k+j.val) ω=1) ∧
      ∀ i < k, ¬∀ j : Fin 3, ξ (3*i+j.val) ω=1) ∧
    (∀ᵐ ω ∂P, J ω = K ω ∧ (T ω ≤ ((3*(K ω+1):ℕ):WithTop ℕ)) ∧ T ω ≠ ⊤) ∧
    HasLaw K (geometricMeasure (p^3)) P ∧
    Integrable (fun ω => ((K ω+1 : ℕ) : ℝ)) P ∧ (∫ ω, ((K ω+1:ℕ):ℝ) ∂P)=1/(p:ℝ)^3 := by
  classical
  intro W B J K T
  let ν := bernoulliMeasure (1:ℝ) 0 p
  let Q := Measure.infinitePi (fun _ : Fin 3 => ν)
  have hW : HasLaw W (Gaussian.rejectionSamplerIidLaw Q) P :=
    source_iid_block_law P ν ξ hm hi hl 3 (by decide)
  have hB : MeasurableSet B := measurableSet_singleton _
  have hQ : Q B = ENNReal.ofReal ((p : ℝ)^3) := by
    simp [Q,B,ν,Measure.infinitePi_eq_pi,Measure.pi_singleton,ENNReal.ofReal_pow p.property.1]
    congr 1
    exact ENNReal.ofReal_coe_nnreal.symm
  have hpos := hQ.trans_ne (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hp _))
  have he : Gaussian.rejectionSamplerSuccessParameter Q B = p^3 := by
    apply Subtype.ext
    change (Q B).toReal = (p : ℝ)^3
    simp [hQ,ENNReal.toReal_ofReal (pow_nonneg p.property.1 3)]
  have hk : HasLaw K (geometricMeasure (p^3)) P := he ▸
    (Gaussian.rejectionSampler_index_geometric_hasLaw Q B hB hpos).comp hW
  have finite : ∀ᵐ ω ∂P, J ω < ⊤ :=
    (hW.ae_iff (p:=fun w => Gaussian.rejectionSamplerFirstTime B w<⊤)
      (by have hh := Gaussian.rejectionSampler_firstTime_measurable B hB; fun_prop)).mpr
      (Gaussian.rejectionSampler_termination_ae Q B hB hpos)
  have event (ω : Ω) (k : ℕ) : J ω=k ↔ (∀ j : Fin 3, ξ (3*k+j.val) ω=1) ∧
      ∀ i < k, ¬∀ j : Fin 3, ξ (3*i+j.val) ω=1 := by
    rw [show J ω=k ↔ _ from Gaussian.rejectionSampler_firstTime_eq_iff B (W ω) k]
    simp only [Gaussian.rejectionSamplerFirstEvent,mem_ofPred_eq,B,mem_singleton_iff,funext_iff,W]
  have source := three_success_game_first_time P ξ hm hi p hp hl
  have hdom : ∀ᵐ ω ∂P, J ω = K ω ∧ (T ω ≤ ((3*(K ω+1):ℕ):WithTop ℕ)) ∧ T ω ≠ ⊤ := by
    filter_upwards [finite] with ω hfin
    have hj := Gaussian.rejectionSampler_firstTime_eq_index B (W ω) hfin
    have hw := ((event ω _).mp hj).1
    let k := K ω
    have bound : T ω ≤ ((3*(k+1):ℕ):WithTop ℕ) := by
      apply (source.2.2.2.2.2.1 _ ω).mpr
      refine ⟨3*(k+1),le_rfl,by omega,?_,?_,?_⟩
      · simpa [show 3*(k+1)-3=3*k from by omega,k] using hw 0
      · simpa [show 3*(k+1)-2=3*k+1 from by omega,k] using hw 1
      · simpa [show 3*(k+1)-1=3*k+2 from by omega,k] using hw 2
    exact ⟨hj,bound,ne_top_of_le_ne_top WithTop.coe_ne_top bound⟩
  have hsucc := (hasLaw_map (P:=geometricMeasure (p^3)) (measurable_of_countable Nat.succ).aemeasurable).comp hk
  obtain ⟨_,hint,hmean⟩ := Markov.positive_geometric_series_and_mean (p^3) (pow_pos hp 3)
  exact ⟨event,hdom,hk,hsucc.integrable_comp hint,
    (hsucc.integral_comp (f:=fun n : ℕ => (n : ℝ)) (measurable_of_countable _).aestronglyMeasurable).trans hmean⟩

end ProSto.Martingales
