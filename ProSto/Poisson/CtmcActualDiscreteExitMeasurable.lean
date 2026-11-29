import ProSto.Poisson.CtmcActualDiscreteExitFiniteness

/-! Measurability of the actual positive holding count and exit destination,
with explicit values on the missing-exit event. -/
open MeasureTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmcChangeCount_measurable (m : ℕ) :
    Measurable (fun z : ℕ → E => sourceCtmcChangeCount z m) := by
  let f : (Fin (m+1) → E) → ℕ := fun a => ((Finset.range m).filter
    (fun j => if h : j < m then a ⟨j+1, by omega⟩ ≠ a ⟨j, by omega⟩ else False)).card
  have hf : Measurable f := measurable_of_countable f
  have hp : Measurable (fun z : ℕ → E => fun i : Fin (m+1) => z i.val) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
  convert hf.comp hp using 1
  funext z
  unfold sourceCtmcChangeCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  simp only [Finset.mem_range.mp hj, dite_true]

theorem sourceCtmcFirstExitIndex_measurable : Measurable (sourceCtmcFirstExitIndex (E := E)) := by
  apply measurable_of_Iic
  intro b
  cases b with
  | top => simp
  | coe m =>
    have he : sourceCtmcFirstExitIndex ⁻¹' Iic (m : WithTop ℕ) =
        {z : ℕ → E | 1 ≤ sourceCtmcChangeCount z m} := by
      ext z
      exact sourceCtmcFirstExitIndex_le_iff z m
    convert measurableSet_le measurable_const (sourceCtmcChangeCount_measurable (E := E) m) using 1

def sourceCtmcFirstExitCount (z : ℕ → E) : ℕ := (sourceCtmcFirstExitIndex z).untopD 0

def sourceCtmcFirstExitDestination (z : ℕ → E) : E := z (sourceCtmcFirstExitCount z)

theorem sourceCtmcFirstExitCount_measurable : Measurable (sourceCtmcFirstExitCount (E := E)) :=
  sourceCtmcFirstExitIndex_measurable.untopD 0

theorem sourceCtmcFirstExitDestination_measurable :
    Measurable (sourceCtmcFirstExitDestination (E := E)) := by
  have hev : Measurable (fun p : (ℕ → E) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left (fun n => measurable_pi_apply n)
  exact hev.comp (measurable_id.prodMk sourceCtmcFirstExitCount_measurable)

end ProSto.Poisson
