import ProSto.Markov.SourceFiniteLatticeIsingLaw
import ProSto.Markov.SourceGibbsRandomScanErgodic

/-! The finite-site Hamiltonian, partition function, and original Gibbs sampler. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

/-- A discrete countable spin-configuration space in this chapter necessarily
has finitely many sites. -/
theorem countable_binary_spin_space_finite_sites (Λ : Type*) [Countable (Λ → Bool)] : Finite Λ := by
  classical
  by_contra h
  letI : Infinite Λ := not_finite_iff_infinite.mp h
  obtain ⟨code,hcode⟩ := Countable.exists_injective_nat (Λ → Bool)
  let encode (A : Set Λ) := fun x => decide (x∈A)
  have inj : Function.Injective encode := by
    intro A B e;ext x
    have t := congrFun e x
    simpa [encode] using t
  exact Function.cantor_injective _ ((Infinite.natEmbedding Λ).injective.comp (hcode.comp inj))

theorem gibbs_unnormalized_finite_measure {E : Type*} [Countable E] [Nonempty E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (H : E → ℝ)
    (finite : Summable (fun s => Real.exp (-H s))) :
    let w := sourceReversibleWeightMeasure (fun x => ENNReal.ofReal (Real.exp (-H x)))
    (∀ x, w.real {x} = Real.exp (-H x)) ∧
      w univ = ENNReal.ofReal (gibbsPartitionSum H) ∧
      (w univ)⁻¹ • w = gibbsMeasure H ∧ IsProbabilityMeasure (gibbsMeasure H) := by
  intro w
  have atom x : w {x} = ENNReal.ofReal (Real.exp (-H x)) := sourceReversibleWeightMeasure_singleton _ _
  have mass : w univ = ENNReal.ofReal (gibbsPartitionSum H) := by
    change (Measure.sum _) univ = _
    rw [Measure.sum_apply _ MeasurableSet.univ,gibbsPartitionSum,
      ENNReal.ofReal_tsum_of_nonneg (fun x => (Real.exp_pos (-H x)).le) finite]
    simp
  have law := gibbs_probability_and_atoms H finite
  refine ⟨fun x => by rw [Measure.real,atom,ENNReal.toReal_ofReal (Real.exp_pos _).le],mass,?_,law.2.1⟩
  apply Measure.ext_of_singleton;intro x
  rw [Measure.smul_apply,smul_eq_mul,mass,atom,gibbsMeasure,sourceReversibleWeightMeasure_singleton,
    ENNReal.ofReal_div_of_pos law.1,div_eq_mul_inv,mul_comm]

variable {d : ℕ}
def archivedIsingHamiltonian (Λ : Finset (Fin d → ℤ)) (ε m : ℝ) (s : Fin (Fintype.card Λ) → Bool) : ℝ :=
  ε*(∑ p ∈ isingBonds Λ, isingSpin (s (Fintype.equivFin Λ p.1))*isingSpin (s (Fintype.equivFin Λ p.2))) +
    m*∑ i, isingSpin (s i)

/-- The finite lattice is identified with its coordinate-indexed configuration
space using a bijection; the printed interaction and external-field signs are retained. -/
theorem archived_ising_configuration_energy (Λ : Finset (Fin d → ℤ)) (ε m β : ℝ) (hb : 0 < β) :
    let H := archivedIsingHamiltonian Λ ε m
    let w := sourceReversibleWeightMeasure (fun s => ENNReal.ofReal (Real.exp (-(β*H s))))
    let π := gibbsMeasure (fun s => β*H s)
    Nonempty ((Λ → Bool) ≃ (Fin (Fintype.card Λ) → Bool)) ∧
      (∀ s, w.real {s} = Real.exp (-(β*H s))) ∧
      (∀ s, H s = ε * (∑ p ∈ isingBonds Λ,
        isingSpin (s (Fintype.equivFin Λ p.1))*isingSpin (s (Fintype.equivFin Λ p.2))) + m * ∑ i, isingSpin (s i)) ∧
      w univ = ENNReal.ofReal (gibbsPartitionSum (fun s => β*H s)) ∧
      (w univ)⁻¹ • w = π ∧ IsProbabilityMeasure π ∧
      ∀ s t, (π.real {s} ≤ π.real {t} ↔ H t ≤ H s) ∧ (π.real {s} < π.real {t} ↔ H t < H s) := by
  intro H w π
  obtain ⟨atoms,total,norm,prob⟩ := gibbs_unnormalized_finite_measure (fun s => β*H s) (hasSum_fintype _).summable
  refine ⟨⟨Equiv.arrowCongr (Fintype.equivFin Λ) (Equiv.refl _)⟩,atoms,fun _ => rfl,total,norm,prob,?_⟩
  intro s t
  have r := gibbs_energy_order_and_ratio (fun s => β*H s) (hasSum_fintype _).summable s t
  exact ⟨r.1.trans (mul_le_mul_iff_right₀ hb),r.2.1.trans (mul_lt_mul_iff_of_pos_left hb)⟩

theorem archived_ising_sampler_limit {Ω : Type*} [MeasurableSpace Ω] (Λ : Finset (Fin d → ℤ))
    [NeZero (Fintype.card Λ)] (ε m β : ℝ) (q : Fin (Fintype.card Λ) → ℝ≥0∞)
    (sum : ∑' i, q i=1) (positive : ∀ i, 0 < q i) :
    let H := archivedIsingHamiltonian Λ ε m
    let π := gibbsMeasure (fun s => β*H s)
    let R := fun x y => (gibbsRandomScanRow π q x).real {y}
    ∀ S : SourceMarkovProcess Ω (Fin (Fintype.card Λ) → Bool), S.transition = realKernelENN R →
      Tendsto (fun n => sourceTotalVariation (S.measure.map fun ω => S.trajectory ω n) π) atTop (𝓝 0) := by
  intro H π R
  have law := gibbs_probability_and_atoms (fun s => β*H s) (hasSum_fintype _).summable
  letI : IsProbabilityMeasure π := law.2.1
  have pos s : 0 < π {s} := (ENNReal.toReal_pos_iff.mp (law.2.2 s).2).1
  exact (gibbs_random_scan_metropolis_convergence (Ω := Ω) π pos q sum positive).2.2.2.2
/-- The ratio of the two conditional spin probabilities has no partition
function or complementary-coordinate normalizer. It determines the binary
conditional distribution used by the Gibbs sampler. -/
theorem archived_ising_conditional_spin_ratio (Λ : Finset (Fin d → ℤ)) (ε m β : ℝ)
    (x : Fin (Fintype.card Λ) → Bool) (i : Fin (Fintype.card Λ)) :
    let H := archivedIsingHamiltonian Λ ε m
    let π := gibbsMeasure (fun s => β*H s)
    let C := gibbsConditionalCoordinate π i x
    IsProbabilityMeasure C ∧
      C.real {true} / C.real {false} =
        Real.exp (β*(H (Function.update x i false)-H (Function.update x i true))) := by
  intro H π C
  have law := gibbs_probability_and_atoms (fun s => β*H s) (hasSum_fintype _).summable
  letI : IsProbabilityMeasure π := law.2.1
  have pos s : 0 < π {s} := (ENNReal.toReal_pos_iff.mp (law.2.2 s).2).1
  have data := gibbs_original_conditional_coordinate π pos π id measurable_id (by simp) i x
  have hc : 0 < ((π (gibbsCoordinateFiber i x))⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos data.2.1.ne' (measure_ne_top _ _))
  refine ⟨data.2.2.1,?_⟩
  change (C {true}).toReal / (C {false}).toReal = _
  rw [show C {true} = _ from data.2.2.2.2 true,show C {false} = _ from data.2.2.2.2 false,
    ENNReal.toReal_mul,ENNReal.toReal_mul,mul_div_mul_left _ _ hc.ne']
  have ratio := (gibbs_energy_order_and_ratio (fun s => β*H s) (hasSum_fintype _).summable
    (Function.update x i true) (Function.update x i false)).2.2
  exact ratio.trans (congrArg Real.exp (by ring))

/-- The equilibrium law identifies only the products βε and βm. -/
theorem archived_ising_parameter_rescaling (Λ : Finset (Fin d → ℤ)) (ε m β c : ℝ) (hc : 0 < c) :
    let π := fun (β ε m : ℝ) => gibbsMeasure (fun s => β*archivedIsingHamiltonian Λ ε m s)
    π (β/c) (c*ε) (c*m) = π β ε m ∧
    ∀ q x, gibbsRandomScanRow (π (β/c) (c*ε) (c*m)) q x = gibbsRandomScanRow (π β ε m) q x := by
  intro π
  have eq : π (β/c) (c*ε) (c*m) = π β ε m := by
    apply congrArg gibbsMeasure
    funext s
    unfold archivedIsingHamiltonian
    field_simp
  exact ⟨eq,fun q x => congrArg (fun a => gibbsRandomScanRow a q x) eq⟩
end ProSto.Markov
