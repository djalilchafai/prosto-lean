import ProSto.Poisson.InsurancePoissonRuinLadderFirstCrossing

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

def insuranceRuinLadderShiftFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (n : ℕ) : Filtration ℕ m where
  seq k := insuranceRuinLadderFiltration Z hZ (n+k)
  mono' := fun _ _ h => (insuranceRuinLadderFiltration Z hZ).mono (Nat.add_le_add_left h n)
  le' := fun k => (insuranceRuinLadderFiltration Z hZ).le (n+k)

theorem insuranceRuinLadderTailSum_adapted {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (n : ℕ) :
    Adapted (insuranceRuinLadderShiftFiltration Z hZ n)
      (insuranceRuinLadderSum (fun i ω => insuranceRuinLadderTail Z n ω i)) := by
  intro k
  apply Finset.measurable_sum
  intro i hi
  exact insuranceRuinLadder_coordinate_measurable Z hZ (n+k) (n+i)
    (Nat.add_lt_add_left (Finset.mem_range.mp hi) n)

def insuranceRuinLadderNext {Ω : Type*} (Z : ℕ → Ω → ℝ) (c : ℝ)
    (τ : Ω → WithTop ℕ) (ω : Ω) : WithTop ℕ :=
  τ ω + insuranceRuinLadderFirstCrossing (fun i (u : ℕ → ℝ) => u i) c
    (insuranceRuinLadderStoppedTail Z τ ω)

theorem insuranceRuinLadderNext_isStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (c : ℝ)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime (insuranceRuinLadderFiltration Z hZ) τ) :
    IsStoppingTime (insuranceRuinLadderFiltration Z hZ) (insuranceRuinLadderNext Z c τ) := by
  apply isStoppingTime_of_measurableSet_eq
  intro m
  have hset : {ω | insuranceRuinLadderNext Z c τ ω = m} =
      ⋃ n : ℕ, ⋃ k : ℕ, ⋃ (_ : n+k=m),
        {ω | τ ω = n} ∩ {ω | insuranceRuinLadderFirstCrossing
          (fun i ω => insuranceRuinLadderTail Z n ω i) c ω = k} := by
    have hu (k : ℕ) : (k : WithTop ℕ).untopD 0 = k := rfl
    have heval (n : ℕ) (ω : Ω) : insuranceRuinLadderFirstCrossing (fun i (u : ℕ → ℝ) => u i) c
        (insuranceRuinLadderTail Z n ω) =
        insuranceRuinLadderFirstCrossing (fun i ω => insuranceRuinLadderTail Z n ω i) c ω := rfl
    ext ω
    have hadd (a b : WithTop ℕ) : a+b=(m : WithTop ℕ) ↔
        ∃ n k : ℕ, (n : WithTop ℕ)=a ∧ (k : WithTop ℕ)=b ∧ n+k=m :=
      WithTop.add_eq_coe
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,insuranceRuinLadderNext]
    rw [hadd]
    constructor
    · rintro ⟨n,k,hn,hk,hnk⟩
      refine ⟨n,k,hnk,hn.symm,?_⟩
      simpa only [insuranceRuinLadderStoppedTail,← hn,hu,heval] using hk.symm
    · rintro ⟨n,k,hnk,hn,hk⟩
      refine ⟨n,k,hn.symm,?_,hnk⟩
      simpa only [insuranceRuinLadderStoppedTail,hn,hu,heval] using hk.symm
  refine hset ▸ ?_
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro hnk
  have ht : IsStoppingTime (insuranceRuinLadderShiftFiltration Z hZ n)
      (insuranceRuinLadderFirstCrossing (fun i ω => insuranceRuinLadderTail Z n ω i) c) :=
    (insuranceRuinLadderTailSum_adapted Z hZ n).isStoppingTime_hittingAfter measurableSet_Ioi
  exact ((insuranceRuinLadderFiltration Z hZ).mono (by omega) _ (hτ.measurableSet_eq n)).inter
    (by
      have hh := ht.measurableSet_eq k
      change MeasurableSet[insuranceRuinLadderFiltration Z hZ (n+k)] _ at hh
      exact hnk ▸ hh)

theorem insuranceRuinLadderNext_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (c : ℝ) (hcross : ∀ᵐ ω ∂P, insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime (insuranceRuinLadderFiltration Z hZ) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, insuranceRuinLadderNext Z c τ ω ≠ ⊤ := by
  have hlaw := insuranceRuinLadderStoppedTail_crossing_law P Z hZ hi heq τ hτ hfin c
  have hf := hlaw.symm.ae_snd (measurableSet_singleton (⊤ : WithTop ℕ)).compl hcross
  filter_upwards [hfin,hf] with ω h1 h2
  exact WithTop.add_ne_top.mpr ⟨h1,h2⟩

end ProSto.Poisson
