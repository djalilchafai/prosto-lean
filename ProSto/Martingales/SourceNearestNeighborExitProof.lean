import ProSto.Martingales.SourceNearestNeighborGeometricExit
import ProSto.Martingales.SourceNearestNeighborExitCLT
import ProSto.Martingales.SourceNearestNeighborRandomStartLaplace
import ProSto.Martingales.MartingaleCltFullSourceTheorem

/-! Assembly of the original random-start nearest-neighbour interval examples.
The geometric trial and the central-limit proof apply to the same stopping time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} [m : MeasurableSpace Ω]

omit m in
theorem source_interval_block_supremum (M : ℕ → Ω → ℤ) (ω : Ω) (a b : ℤ) (N k : ℕ) (hN : 0<N) :
    b-a < (Finset.range N).sup' ⟨0,Finset.mem_range.mpr hN⟩ (fun j => |M (N*k+j) ω-M (N*k) ω|) ↔
      ∃ j : Fin N, b-a < |M (N*k+j.val) ω-M (N*k) ω| := by
  erw [Finset.lt_sup'_iff]
  simp only [Finset.mem_range]
  exact ⟨fun ⟨j,hj,he⟩ => ⟨⟨j,hj⟩,he⟩,fun ⟨j,he⟩ => ⟨j.val,j.isLt,he⟩⟩

theorem source_interval_block_threshold (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℤ)
    (hs : ∀ᵐ ω ∂P, Z ω∈({-1,0,1}:Set ℤ)) (a b : ℤ) (hab : a<b) (N : ℕ) (hN : 0<N)
    (c : ℝ) (hc : 0 < P {ω | c≤(Z ω:ℝ)}) (h : ((N:ℝ)-1)*c>(b:ℝ)-a) :
    (b-a).toNat+1<N := by
  have le : c≤1 := by
    by_contra! hgt
    have hn : ∀ᵐ ω ∂P, ¬c≤(Z ω:ℝ) := by
      filter_upwards [hs] with ω hω
      simp only [mem_insert_iff,mem_singleton_iff] at hω
      rcases hω with e|e|e <;> rw [e] <;> push_cast <;> linarith
    exact hc.ne' (by simpa only [not_not] using ae_iff.mp hn)
  have N1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hg : (b:ℝ)-a+1<N := by linarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr N1)]
  exact_mod_cast (show (b-a).toNat+1<N from by
    have hz : b-a+1<(N:ℤ) := by exact_mod_cast hg
    omega)

theorem source_iid_interval_exit_proof (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (M : ℕ → Ω → ℤ) (hm : ∀ n, Measurable (M n))
    (mart : Martingale (fun n ω => (M n ω:ℝ)) F P)
    (a b : ℤ) (hab : a<b) (h0 : ∀ᵐ ω ∂P, M 0 ω∈Icc a b)
    (hs : ∀ n, ∀ᵐ ω ∂P, M (n+1) ω-M n ω∈({-1,0,1}:Set ℤ))
    (hi : iIndepFun (fun n ω => M (n+1) ω-M n ω) P)
    (hid : ∀ n, IdentDistrib (fun ω => M (n+1) ω-M n ω) (fun ω => M 1 ω-M 0 ω) P P)
    (mean : (∫ ω, ((M 1 ω-M 0 ω:ℤ):ℝ) ∂P)=0)
    (var : Var[fun ω => ((M 1 ω-M 0 ω:ℤ):ℝ);P]=1) :
    let T := hittingAfter M {a,b} 0
    let L := fun ω => (((T ω).untopD 0:ℕ):ℝ)
    let Y := fun n ω => ((M n ω:ℝ)-(M 0 ω:ℝ))/Real.sqrt n
    let N := (b-a).toNat+2
    let A := fun k => {ω | ∃ j : Fin N, b-a < |M (N*k+j.val) ω-M (N*k) ω|}
    Measurable[F 0] (M 0) ∧ (∀ n ω, M n ω=M 0 ω+∑ k ∈ Finset.range n,(M (k+1) ω-M k ω)) ∧
    TendstoInDistribution Y atTop id (fun _ => P) (gaussianReal 0 1) ∧
    (∀ n : ℕ, P.real {ω | T ω=⊤} ≤ P.real {ω | (n:WithTop ℕ)<T ω} ∧
      P.real {ω | (n:WithTop ℕ)<T ω} ≤ P.real {ω | M n ω∈Icc a b}) ∧
    Tendsto (fun n => P.real {ω | M n ω∈Icc a b}) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂P, T ω≠⊤) ∧ limsup A atTop ⊆ ⋃ k,A k ∧
    (∀ᵐ ω ∂P, ω∈(⋃ k,A k) → T ω<⊤) ∧
    (∃ θ : ℝ, 0<θ ∧ Integrable (fun ω => Real.exp (θ*L ω)) P) ∧
    (∀ j : ℕ, Integrable (fun ω => (L ω)^j) P) ∧ Integrable L P ∧
    ∀ θ : ℝ, 0<θ → let h := Real.exp θ
                    let s := h+Real.sqrt (h^2-1)
                    let r := s⁻¹
                    let d := (b:ℝ)-a
                    let x := fun ω => (M 0 ω:ℝ)-a
                    (∫ ω,Real.exp (-θ*L ω) ∂P)=
                      ((s^d-1)*(∫ ω,r^(x ω) ∂P)+(1-r^d)*(∫ ω,s^(x ω) ∂P))/(s^d-r^d) := by
  intro T L Y N A
  have clt := source_iid_interval_exit_clt P M hm a b hab h0 hs hi hid mean var
  have geo := source_iid_interval_geometric_exit P M hm a b hab h0 hs hi hid mean var N (by dsimp [N]; omega)
  have moments := geo.2.2.2.2.2.2.2.2.2.2
  have sign : ∀ᵐ ω ∂P, ∀ n, M (n+1) ω-M n ω=1 ∨ M (n+1) ω-M n ω = -1 := by
    apply ae_all_iff.mpr
    intro n
    let Z := fun k ω => M (k+1) ω-M k ω
    let ν := bernoulliMeasure (1:ℤ) (-1) (⟨1/2,by norm_num⟩ : unitInterval)
    have hZ (k) : Measurable (Z k) := (hm _).sub (hm k)
    have hν := (source_centered_nearest_neighbor_stake P (Z 0) (hZ 0) (hs 0) mean var).2.2
    have law : HasLaw (Z n) ν P := ⟨(hZ n).aemeasurable,(hid n).map_eq.trans hν.map_eq⟩
    apply (law.ae_iff (p:=fun z => z=1 ∨ z = -1) (by fun_prop)).mpr
    rw [ae_iff]
    apply bernoulliMeasure_apply_of_notMem_of_notMem
    · measurability
    · simp
    · simp
  have adapt : Measurable[F 0] (M 0) := by
    simpa only [Function.comp_def,Int.floor_intCast] using Int.measurable_floor.comp (mart.stronglyAdapted 0).measurable
  refine ⟨adapt,?_,clt.1,clt.2.1,clt.2.2.1,clt.2.2.2,?_,?_,moments.1,moments.2.1,moments.2.2,?_⟩
  · intro n ω
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; omega
  · intro ω hω
    obtain ⟨k,h⟩ := (mem_limsup_iff_frequently_mem.mp hω).exists
    exact mem_iUnion.mpr ⟨k,h⟩
  · filter_upwards [h0,ae_all_iff.mpr hs] with ω hinit increments hω
    obtain ⟨k,hk⟩ := mem_iUnion.mp hω
    have force := source_block_exit_forced M a b N ω hinit increments k
    exact (force.2 (force.1.mpr hk)).trans_lt (WithTop.coe_lt_top _)
  · intro θ hθ
    exact (source_random_start_interval_laplace P F M mart a b hab h0 sign clt.2.2.2 θ hθ).2.2.2.2.2.2

end ProSto.Martingales
