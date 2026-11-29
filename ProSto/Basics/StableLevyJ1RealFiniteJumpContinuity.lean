import ProSto.Basics.StableLevyJ1RealFiniteJumpPaths

/-! Finite real arrival vectors give continuous J1 trajectory maps at
positive strictly ordered arrivals that avoid the terminal time. Arrivals
outside the horizon are removed by a locally fixed active-index set. -/
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1RealFiniteJumpPath_active (k : ℕ) (u z : Fin k → ℝ)
    (A : Finset (Fin k)) (hA : ∀ i,i ∈ A ↔ u i ≤ 1) :
    stableLevyJ1RealFiniteJumpPath u z =
      stableLevyJ1FiniteJumpPath (fun j : Fin A.card => stableLevyJ1ClippedTime (u (A.orderIsoOfFin rfl j).val))
        (fun j : Fin A.card => z (A.orderIsoOfFin rfl j).val) := by
  classical
  apply StableLevyJ1Path.ext
  funext t
  change (∑ i, (if u i ≤ 1 then z i else 0)*stableLevyJ1CutJump (stableLevyJ1ClippedTime (u i)) t) = _
  let f := fun i => z i*stableLevyJ1CutJump (stableLevyJ1ClippedTime (u i)) t
  calc
    _ = ∑ i ∈ A,f i := by
      have he : A = Finset.univ.filter (fun i => u i ≤ 1) := by ext i;simp [hA]
      rw [he,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp_all [f]
    _ = ∑ i : A,f i.val := Finset.sum_subtype A (fun _ => Iff.rfl) f
    _ = _ := (Fintype.sum_equiv (A.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)).symm

theorem stableLevyJ1RealFiniteJumpPath_tendsto (k : ℕ) (u z : Fin k → ℝ)
    (v w : ℕ → Fin k → ℝ) (hu : StrictMono u) (hu0 : ∀ i,0 < u i) (hu1 : ∀ i,u i ≠ 1)
    (hv : ∀ i,Tendsto (fun n => v n i) atTop (𝓝 (u i)))
    (hw : ∀ i,Tendsto (fun n => w n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => stableLevyJ1RealFiniteJumpPath (v n) (w n)) atTop
      (𝓝 (stableLevyJ1RealFiniteJumpPath u z)) := by
  classical
  let A := Finset.univ.filter (fun i => u i ≤ 1)
  let O := A.orderIsoOfFin rfl
  have hA (i : Fin k) : i ∈ A ↔ u i ≤ 1 := by simp [A]
  have hactive : ∀ᶠ n in atTop,∀ i,i ∈ A ↔ v n i ≤ 1 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : u i ≤ 1
    · have hh : u i < 1 := lt_of_le_of_ne h (hu1 i)
      filter_upwards [(tendsto_order.mp (hv i)).2 1 hh] with n hn
      exact ⟨fun _ => hn.le,fun _ => (hA i).mpr h⟩
    · filter_upwards [(tendsto_order.mp (hv i)).1 1 (lt_of_not_ge h)] with n hn
      exact ⟨fun hi => False.elim (h ((hA i).mp hi)),fun hvn => False.elim ((not_le.mpr hn) hvn)⟩
  let U := fun j : Fin A.card => stableLevyJ1ClippedTime (u (O j).val)
  have hmem (j : Fin A.card) : u (O j).val ∈ Icc (0 : ℝ) 1 :=
    ⟨(hu0 _).le,(hA _).mp (O j).property⟩
  have hval (j : Fin A.card) : (U j).val = u (O j).val := by
    exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) (hmem j))
  have hmono : StrictMono U := by
    intro i j hij
    change (U i).val < (U j).val
    rw [hval,hval]
    exact hu (O.strictMono hij)
  have hinter (j : Fin A.card) : 0 < U j ∧ U j < 1 := by
    constructor
    · change 0 < (U j).val
      rw [hval]
      exact hu0 _
    · change (U j).val < 1
      rw [hval]
      exact lt_of_le_of_ne (hmem j).2 (hu1 _)
  have ht := stableLevyJ1FiniteJumpPath_tendsto A.card U (fun j => z (O j).val)
    (fun n j => stableLevyJ1ClippedTime (v n (O j).val)) (fun n j => w n (O j).val)
    hmono hinter
    (fun j => stableLevyJ1ClippedTime_continuous.continuousAt.tendsto.comp (hv (O j).val))
    (fun j => hw (O j).val)
  rw [stableLevyJ1RealFiniteJumpPath_active k u z A hA]
  apply ht.congr'
  filter_upwards [hactive] with n hn
  exact (stableLevyJ1RealFiniteJumpPath_active k (v n) (w n) A hn).symm

theorem stableLevyJ1RealFiniteJumpPath_continuousAt (k : ℕ) (u z : Fin k → ℝ)
    (hu : StrictMono u) (hu0 : ∀ i,0 < u i) (hu1 : ∀ i,u i ≠ 1) :
    ContinuousAt (fun q : (Fin k → ℝ) × (Fin k → ℝ) => stableLevyJ1RealFiniteJumpPath q.1 q.2) (u,z) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro q hq
  exact stableLevyJ1RealFiniteJumpPath_tendsto k u z (fun n => (q n).1) (fun n => (q n).2) hu hu0 hu1
    (fun i => (continuous_apply i).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hq))
    (fun i => (continuous_apply i).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hq))

end ProSto.Basics
