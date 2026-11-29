import ProSto.Conditioning.GaltonWatsonRecursivePopulation
import ProSto.Conditioning.GaltonWatsonCurrentRowPastIndependence

/-! Measurability of the source population history with respect to offspring
rows already used by the recursion. This bridges the actual recursive Z_n to
the iid-row independence theorem. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

noncomputable def galtonWatsonPastRowsSigma (n : ℕ) : MeasurableSpace GaltonWatsonOffspringArray :=
  ⨆ j ∈ Set.Iio n,
    MeasurableSpace.comap (fun ω : GaltonWatsonOffspringArray => ω j) inferInstance

noncomputable def galtonWatsonHistorySigma (n : ℕ) : MeasurableSpace GaltonWatsonOffspringArray :=
  ⨆ j ∈ Set.Iic n,
    MeasurableSpace.comap (fun ω => galtonWatsonPopulation j ω) inferInstance

def galtonWatsonNextPopulation (z : ℕ) (row : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range z, row k

theorem galtonWatsonNextPopulation_measurable :
    Measurable (fun p : ℕ × (ℕ → ℕ) => galtonWatsonNextPopulation p.1 p.2) := by
  apply measurable_nat_of_measurable_fibers
  intro y
  have hfiber : {p : ℕ × (ℕ → ℕ) | galtonWatsonNextPopulation p.1 p.2 = y} =
      ⋃ z, {p | p.1 = z} ∩ {p | galtonWatsonNextPopulation z p.2 = y} := by
    ext p
    simp [galtonWatsonNextPopulation]
  rw [hfiber]
  refine MeasurableSet.iUnion fun z => ?_
  have hsum : Measurable (fun row : ℕ → ℕ => ∑ k ∈ Finset.range z, row k) := by
    fun_prop
  exact measurable_fst (measurableSet_singleton z) |>.inter
    ((hsum.comp measurable_snd) (measurableSet_singleton y))

private theorem galtonWatsonPastRows_mono (n : ℕ) :
    galtonWatsonPastRowsSigma n ≤ galtonWatsonPastRowsSigma (n + 1) := by
  unfold galtonWatsonPastRowsSigma
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  apply le_iSup_of_le j
  have hj' : j < n := Set.mem_Iio.mp hj
  apply le_iSup_of_le (show j ∈ Set.Iio (n + 1) by exact Nat.lt_succ_of_lt hj')
  exact le_rfl

theorem galtonWatsonPopulation_measurable_pastRows :
    ∀ n, Measurable[galtonWatsonPastRowsSigma n] (galtonWatsonPopulation n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have hZ : Measurable[galtonWatsonPastRowsSigma (n + 1)]
          (galtonWatsonPopulation n) :=
        Measurable.mono (f := galtonWatsonPopulation n) ih
          (galtonWatsonPastRows_mono n) le_rfl
      have hrow : Measurable[galtonWatsonPastRowsSigma (n + 1)]
          (fun ω : GaltonWatsonOffspringArray => ω n) := by
        apply measurable_iff_comap_le.mpr
        unfold galtonWatsonPastRowsSigma
        exact le_iSup_of_le n <| le_iSup_of_le (show n ∈ Set.Iio (n + 1) by
          exact Nat.lt_succ_self n) le_rfl
      have hpair : Measurable[galtonWatsonPastRowsSigma (n + 1)]
          (fun ω => (galtonWatsonPopulation n ω, ω n)) := hZ.prodMk hrow
      have hcomp := galtonWatsonNextPopulation_measurable.comp hpair
      have hrec : galtonWatsonPopulation (n + 1) =
          fun ω => galtonWatsonNextPopulation (galtonWatsonPopulation n ω) (ω n) := by
        funext ω
        rfl
      rw [hrec]
      exact hcomp

theorem galtonWatsonHistorySigma_le_pastRows (n : ℕ) :
    galtonWatsonHistorySigma n ≤ galtonWatsonPastRowsSigma n := by
  unfold galtonWatsonHistorySigma
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  have hpop : Measurable[galtonWatsonPastRowsSigma j] (galtonWatsonPopulation j) :=
    galtonWatsonPopulation_measurable_pastRows j
  have hmono : galtonWatsonPastRowsSigma j ≤ galtonWatsonPastRowsSigma n := by
    unfold galtonWatsonPastRowsSigma
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    apply le_iSup_of_le i
    have hi' : i < j := Set.mem_Iio.mp hi
    have hj' : j ≤ n := Set.mem_Iic.mp hj
    apply le_iSup_of_le (show i ∈ Set.Iio n by exact lt_of_lt_of_le hi' hj')
    exact le_rfl
  exact hpop.comap_le.trans hmono

end ProSto.Conditioning
