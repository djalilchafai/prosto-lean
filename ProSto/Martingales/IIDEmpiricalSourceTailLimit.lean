import ProSto.Martingales.IIDEmpiricalSourceFiltration
import Mathlib.Probability.Independence.ZeroOne

/-! Source SLLN footnote: deleting finitely many summands leaves the global
extended liminf unchanged. Thus its real representative is genuinely tail
measurable, even without completing the probability space. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace ProSto.Martingales
noncomputable section

theorem iidSource_liminf_vanishing_correction (u v : ℕ→ℝ)
    (h : Tendsto (fun n=>u n-v n) atTop (𝓝 0)) :
    liminf (fun n=>(u n:EReal)) atTop=liminf (fun n=>(v n:EReal)) atTop := by
  let c : ℕ→EReal := fun n=>((u n-v n:ℝ):EReal)
  let w : ℕ→EReal := fun n=>(v n:EReal)
  have hc : Tendsto c atTop (𝓝 (0:EReal)) := by
    simpa only [EReal.coe_zero] using (EReal.tendsto_coe.mpr h)
  have he : (fun n=>(u n:EReal))=c+w := by
    funext n
    change (u n:EReal)=((u n-v n:ℝ):EReal)+(v n:EReal)
    norm_cast
    ring
  rw [he]
  have hsup : limsup c atTop=0 := hc.limsup_eq
  have hinf : liminf c atTop=0 := hc.liminf_eq
  apply le_antisymm
  · have hl := EReal.liminf_add_le (u:=c) (v:=w) (f:=atTop)
      (Or.inl (by rw [hsup]; exact EReal.coe_ne_bot 0))
      (Or.inl (by rw [hsup]; exact EReal.coe_ne_top 0))
    simpa only [hsup,zero_add] using hl
  · simpa only [hinf,zero_add] using (EReal.le_liminf_add (u:=c) (v:=w) (f:=atTop))

@[instance_reducible] def iidSourceTailCutSigma {Ω : Type*} (Z : ℕ→Ω→ℝ) (m : ℕ) : MeasurableSpace Ω :=
  ⨆ k∈Set.Ici m, MeasurableSpace.comap (Z k) inferInstance
@[instance_reducible] def iidSourceTailSigma {Ω : Type*} (Z : ℕ→Ω→ℝ) : MeasurableSpace Ω :=
  limsup (fun k=>MeasurableSpace.comap (Z k) inferInstance) atTop

def iidSourceTailMean {Ω : Type*} (Z : ℕ→Ω→ℝ) (m n : ℕ) : Ω→ℝ :=
  fun ω=>(∑ k∈Finset.Ico m (n+1),Z k ω)/(n+1:ℕ)
def iidSourceEmpiricalLimit {Ω : Type*} (Z : ℕ→Ω→ℝ) : Ω→ℝ :=
  fun ω=>(liminf (fun n=>(iidSourceMean Z n ω:EReal)) atTop).toReal

theorem iidSource_remove_prefix {Ω : Type*} (Z : ℕ→Ω→ℝ) (m : ℕ) (ω : Ω) :
    Tendsto (fun n=>iidSourceMean Z n ω-iidSourceTailMean Z m n ω) atTop (𝓝 0) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (∑ k∈Finset.range m,Z k ω)).comp
    (show Tendsto (fun n:ℕ=>n+1) atTop atTop from tendsto_add_atTop_nat 1)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  dsimp [iidSourceMean,iidSourceBlockSum,iidSourceTailMean]
  rw [Finset.sum_Ico_eq_sub _ (by omega : m≤n+1)]
  ring

theorem iidSourceEmpiricalLimit_tail_measurable {Ω : Type*} (Z : ℕ→Ω→ℝ) :
    Measurable[iidSourceTailSigma Z] (iidSourceEmpiricalLimit Z) := by
  have hcut (m : ℕ) : Measurable[iidSourceTailCutSigma Z m] (iidSourceEmpiricalLimit Z) := by
    have he : iidSourceEmpiricalLimit Z = fun ω=>
        (liminf (fun n=>(iidSourceTailMean Z m n ω:EReal)) atTop).toReal := by
      funext ω
      exact congrArg EReal.toReal
        (iidSource_liminf_vanishing_correction (fun n=>iidSourceMean Z n ω)
          (fun n=>iidSourceTailMean Z m n ω) (iidSource_remove_prefix Z m ω))
    rw [he]
    apply Measurable.ereal_toReal
    apply Measurable.liminf
    intro n
    apply measurable_coe_real_ereal.comp
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro k hk
    apply Measurable.of_comap_le
    exact le_iSup_of_le k (le_iSup_of_le (Finset.mem_Ico.mp hk).1 le_rfl)
  apply Measurable.of_comap_le
  unfold iidSourceTailSigma
  rw [limsup_eq_iInf_iSup_of_nat]
  exact le_iInf fun m=>(hcut m).comap_le

/-- Actual Kolmogorov tail self-independence, derived from the original
independence of the increments' sigma algebras. -/
theorem iidSourceTailSigma_independent_self
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Z : ℕ→Ω→ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z μ) :
    Indep (iidSourceTailSigma Z) (iidSourceTailSigma Z) μ :=
  indep_limsup_atTop_self (fun n=>(hm n).comap_le) hi

end
end ProSto.Martingales
