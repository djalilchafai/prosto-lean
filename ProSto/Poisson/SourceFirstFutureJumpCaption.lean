import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonResidualPath

/-! The labelled first-jump figure in the weak Markov section of the Poisson chapter. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

/-- When Nₛ=m, the first subsequent jump is the remainder of the current
waiting interval. At that exact endpoint the increment is one. -/
theorem sourcePoisson_first_future_jump_path (w : ℕ → ℝ) (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (s : ℝ) (hs : 0 ≤ s) (m : ℕ)
    (hm : sourcePoissonCount w s=m) :
    let δ := sourcePoissonResidual w m s 0
    δ=sourcePoissonArrival w (m+1)-s ∧ δ=w m-(s-sourcePoissonArrival w m) ∧
      0<δ ∧
      (∀ t : ℝ, 0 ≤ t → t<δ → sourcePoissonCount w (s+t)-sourcePoissonCount w s=0) ∧
      sourcePoissonCount w (s+δ)-sourcePoissonCount w s=1 ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ sourcePoissonCount w (s+t)-sourcePoissonCount w s≠0} δ := by
  intro δ
  have he : δ=w m-(s-sourcePoissonArrival w m) := by simp [δ,sourcePoissonResidual]
  have ht : δ=sourcePoissonArrival w (m+1)-s := by rw [he,sourcePoissonArrival_succ]; ring
  obtain ⟨hb,ha⟩ := (sourcePoissonCount_eq_iff_bracket w s hs hp hu m).mp hm
  have hδ : 0<δ := by linarith
  have hbefore (t : ℝ) (ht0 : 0 ≤ t) (hlt : t<δ) :
      sourcePoissonCount w (s+t)-sourcePoissonCount w s=0 := by
    have hn := (sourcePoissonCount_eq_iff_bracket w (s+t) (by linarith) hp hu m).mpr
      ⟨by linarith,by linarith⟩
    rw [hn,hm,Nat.sub_self]
  have hone : sourcePoissonCount w (s+δ)-sourcePoissonCount w s=1 := by
    have hsa : s+δ=sourcePoissonArrival w (m+1) := by linarith
    have hn := (sourcePoissonCount_eq_iff_bracket w (s+δ) (by linarith) hp hu (m+1)).mpr
      ⟨hsa.ge,hsa.trans_lt (sourcePoissonArrival_strictMono w hp (Nat.lt_succ_self _))⟩
    rw [hn,hm]; omega
  exact ⟨ht,he,hδ,hbefore,hone,⟨⟨hδ.le,by rw [hone]; decide⟩,
    fun t ⟨ht0,hjump⟩ => le_of_not_gt fun hlt => hjump (hbefore t ht0 hlt)⟩⟩

/-- On a single event of probability one the caption's first-jump description
holds for all observation times of the actual iid exponential counting process. -/
theorem sourcePoisson_first_future_jump_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0<rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hi : iIndepFun E P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ m : ℕ, sourcePoissonCount (fun i => E i ω) s=m →
      let w := fun i => E i ω
      let δ := sourcePoissonResidual w m s 0
      δ=sourcePoissonArrival w (m+1)-s ∧ δ=E m ω-(s-sourcePoissonArrival w m) ∧ 0<δ ∧
      (∀ t : ℝ, 0 ≤ t → t<δ → sourcePoissonCount w (s+t)-sourcePoissonCount w s=0) ∧
      sourcePoissonCount w (s+δ)-sourcePoissonCount w s=1 ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ sourcePoissonCount w (s+t)-sourcePoissonCount w s≠0} δ := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hi] with ω hg
  exact fun s hs m hm => sourcePoisson_first_future_jump_path (fun i => E i ω) hg.1 hg.2 s hs m hm

end ProSto.Poisson
