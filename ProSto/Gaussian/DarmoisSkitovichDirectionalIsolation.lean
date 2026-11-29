import ProSto.Gaussian.DarmoisSkitovichIsolationSteps
import ProSto.Gaussian.DarmoisSkitovichLocalDifferenceCongruence

/-! Local directional elimination isolates an actual finite-difference
equation for one summand. No smoothness or probability characterization is
an input. The distinct-ratio hypothesis belongs to this intermediate stratum. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_directional_isolation {n : ℕ}
    (a b : Fin (n+1) → ℝ) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0)
    (hd : ∀ j : Fin n, a 0*b j.succ-b 0*a j.succ ≠ 0)
    (f : Fin (n+1) → ℝ → ℝ) (F G : ℝ → ℝ)
    (he : (fun z : ℝ × ℝ => ∑ i, f i (darmoisSkitovichArgument (a i) (b i) z))
      =ᶠ[𝓝 (0,0)] (fun z => F z.1+G z.2)) :
    ∀ᶠ z : ℝ × (Fin (n+2) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) (f 0) z.1 = 0 := by
  classical
  let A : (ℝ × ℝ) → ℝ := fun z => ∑ i, f i (darmoisSkitovichArgument (a i) (b i) z)
  let B : (ℝ × ℝ) → ℝ := fun z => F z.1+G z.2
  let T : (ℝ × (Fin (n+2) → ℝ)) → (ℝ × ℝ) × (Fin (n+2) → ℝ × ℝ) :=
    fun z => ((z.1/a 0,0),darmoisSkitovichIsolationSteps a b z.2)
  have hT : Continuous T := by
    exact ((continuous_fst.div_const _).prodMk continuous_const).prodMk
      ((darmoisSkitovichIsolationSteps_continuous a b).comp continuous_snd)
  have hT0 : T (0,0) = (0,0) := by
    simp [T,darmoisSkitovichIsolationSteps_zero]
  have hTlim : Tendsto T (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa only [hT0] using hT.tendsto (0,0)
  have hh := darmoisSkitovichIteratedDifference_eventually_congr A B he (n+2)
  filter_upwards [hTlim.eventually hh] with z hz
  let hs := List.ofFn (darmoisSkitovichIsolationSteps a b z.2)
  have hmap : hs.map (darmoisSkitovichArgument (a 0) (b 0)) = List.ofFn z.2 := by
    dsimp only [hs]
    rw [List.map_ofFn]
    congr 1
    funext i
    exact darmoisSkitovichIsolationSteps_argument a b ha hb hd z.2 i
  have hbase : darmoisSkitovichArgument (a 0) (b 0) (z.1/a 0,0) = z.1 := by
    simp only [darmoisSkitovichArgument,mul_zero,add_zero]
    field_simp [ha] <;> ring
  have hkill : ∀ j ∈ (Finset.univ : Finset (Fin (n+1))), j ≠ 0 →
      ∃ r : ℝ, (r*b j,-r*a j) ∈ hs := by
    intro j _ hj
    obtain ⟨k,rfl⟩ := Fin.eq_succ_of_ne_zero hj
    refine ⟨z.2 k.succ.succ / (a 0*b k.succ-b 0*a k.succ),?_⟩
    apply List.mem_ofFn.mpr
    refine ⟨k.succ.succ,?_⟩
    simp [darmoisSkitovichIsolationSteps]
  have hleft := darmoisSkitovich_linear_elimination hs Finset.univ a b f 0 (Finset.mem_univ _) hkill
  have hsep : darmoisSkitovichIteratedDifference hs B = 0 := by
    simp only [hs,darmoisSkitovichIsolationSteps,List.ofFn_cons,
      darmoisSkitovichIteratedDifference_cons]
    rw [darmoisSkitovichIteratedDifference_comm,
      darmoisSkitovichIteratedDifference_comm,
      darmoisSkitovichDifference_separated_annihilation,
      darmoisSkitovichIteratedDifference_zero]
  change darmoisSkitovichIteratedDifference hs A (z.1/a 0,0) =
    darmoisSkitovichIteratedDifference hs B (z.1/a 0,0) at hz
  change darmoisSkitovichIteratedDifference hs A = _ at hleft
  rw [hleft,hmap] at hz
  dsimp only at hz
  rw [hbase,hsep] at hz
  exact hz

end ProSto.Gaussian
