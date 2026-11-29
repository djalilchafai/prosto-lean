import ProSto.Basics.SourceDunfordPettisWeakTopology

/-!
# Dunford–Pettis, necessity: weak relative sequential compactness ⇒ u.i.

ch-rappels.tex, remark lines 974–987, implication (iii) ⇒ (i).

* `L¹`-boundedness: a weakly convergent sequence is pointwise bounded on
  `L^∞`, hence bounded in norm by the Banach–Steinhaus theorem applied to the
  functionals `g ↦ ∫ X g` on the Banach space `L^∞`, whose norm is `‖X‖₁`.
* Uniform absolute continuity: by contradiction, a disjointification of the
  bad events followed by a gliding-hump argument against indicator test
  functions of countable unions of the disjoint events.
-/

open MeasureTheory Filter Set Topology Function
open scoped ENNReal
noncomputable section
namespace ProSto.Basics.DunfordPettis

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### `L¹`-boundedness -/

theorem Lp_top_ae_abs_le_norm (g : Lp ℝ ∞ P) : ∀ᵐ ω ∂P, |g ω| ≤ ‖g‖ := by
  have hfin : eLpNorm (⇑g) ∞ P ≠ ∞ := Lp.eLpNorm_ne_top g
  rw [Lp.norm_def]
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)] at hfin ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑g) (μ := P)] with ω hω
  rw [Real.enorm_eq_ofReal_abs] at hω
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hω

/-- The functional `g ↦ ∫ X g` on `L^∞`. -/
def dualFunctional (X : Lp ℝ 1 P) : Lp ℝ ∞ P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ ω, X ω * g ω ∂P
      map_add' := fun g₁ g₂ => by
        rw [← integral_add (integrable_pairing X ⟨_, Lp.memLp g₁⟩)
          (integrable_pairing X ⟨_, Lp.memLp g₂⟩)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with ω hω
        rw [hω]; simp [mul_add]
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with ω hω
        rw [hω]; simp; ring }
    ‖X‖ (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have := abs_integral_mul_le (⇑X) (L1.integrable_coeFn X) (⇑g) ‖g‖
        (Lp_top_ae_abs_le_norm g)
      rw [L1.norm_eq_integral_norm]
      simpa [Real.norm_eq_abs, mul_comm] using this)

theorem dualFunctional_apply (X : Lp ℝ 1 P) (g : Lp ℝ ∞ P) :
    dualFunctional X g = pairing P X ⟨⇑g, Lp.memLp g⟩ := rfl

/-- The sign function, with `x * sgn x = |x|`. -/
def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem mul_sgn (x : ℝ) : x * sgn x = |x| := by
  unfold sgn; split_ifs with h
  · rw [mul_one, abs_of_nonneg h]
  · rw [mul_neg_one, abs_of_neg (not_le.1 h)]

theorem abs_sgn_le (x : ℝ) : |sgn x| ≤ 1 := by unfold sgn; split_ifs <;> simp

theorem measurable_sgn : Measurable sgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem norm_le_norm_dualFunctional [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    ‖X‖ ≤ ‖dualFunctional X‖ := by
  have hm : AEStronglyMeasurable (fun ω => sgn (X ω)) P :=
    (measurable_sgn.comp_aemeasurable (Lp.aestronglyMeasurable X).aemeasurable).aestronglyMeasurable
  have hmem : MemLp (fun ω => sgn (X ω)) ∞ P :=
    memLp_top_of_bound hm 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_sgn_le _)
  set g := hmem.toLp _
  have hg : ‖g‖ ≤ 1 := by
    have := Lp.norm_le_of_ae_bound (f := g) zero_le_one (by
      filter_upwards [MemLp.coeFn_toLp hmem] with ω hω
      rw [hω, Real.norm_eq_abs]; exact abs_sgn_le _)
    simpa using this
  have hval : dualFunctional X g = ‖X‖ := by
    rw [dualFunctional_apply, L1.norm_eq_integral_norm]
    unfold pairing
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem] with ω hω
    rw [hω, mul_sgn, Real.norm_eq_abs]
  calc ‖X‖ = dualFunctional X g := hval.symm
    _ ≤ ‖dualFunctional X g‖ := le_abs_self _
    _ ≤ ‖dualFunctional X‖ * ‖g‖ := (dualFunctional X).le_opNorm g
    _ ≤ ‖dualFunctional X‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- A relatively weakly sequentially compact family is bounded in `L¹`. -/
theorem bounded_of_relSeqCompact [IsProbabilityMeasure P] {I : Type*} (X : I → Lp ℝ 1 P)
    (hX : RelSeqCompact P X) : ∃ C : ℝ, ∀ i, ∫ ω, |X i ω| ∂P ≤ C := by
  by_contra hcon
  push Not at hcon
  choose u hu using fun n : ℕ => hcon n
  obtain ⟨Y, φ, hφ, hT⟩ := hX u
  rw [tendsto_iff] at hT
  have hpt : ∀ g : Lp ℝ ∞ P, ∃ C, ∀ n, ‖dualFunctional (X (u (φ n))) g‖ ≤ C := by
    intro g
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hT ⟨⇑g, Lp.memLp g⟩))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  obtain ⟨n, hn⟩ := exists_nat_ge C'
  have h1 := hu (φ n)
  have h2 : ∫ ω, |X (u (φ n)) ω| ∂P ≤ C' := by
    have := (norm_le_norm_dualFunctional (X (u (φ n)))).trans (hC' n)
    rwa [L1.norm_eq_integral_norm] at this
  have h3 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
  linarith

/-! ### Disjointification of bad events -/

theorem exists_disjoint_bad [IsFiniteMeasure P] {I : Type*} (f : I → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) P) {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ δ : ℝ, 0 < δ → ∃ i A, MeasurableSet A ∧ P A ≤ ENNReal.ofReal δ ∧
      ε < ∫ ω in A, f i ω ∂P) :
    ∃ (j : ℕ → I) (B : ℕ → Set Ω), (∀ m, MeasurableSet (B m)) ∧
      Pairwise (Disjoint on B) ∧ ∀ m, ε / 2 < ∫ ω in B m, f (j m) ω ∂P := by
  have hbad' : ∀ δ : ℝ, ∃ i A, MeasurableSet A ∧ (0 < δ → P A ≤ ENNReal.ofReal δ) ∧
      ε < ∫ ω in A, f i ω ∂P := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨i, A, h1, h2, h3⟩ := hbad δ hδ
      exact ⟨i, A, h1, fun _ => h2, h3⟩
    · obtain ⟨i, A, h1, -, h3⟩ := hbad 1 one_pos
      exact ⟨i, A, h1, fun h => absurd h hδ, h3⟩
  choose ci cA hcAm hcAP hcAint using hbad'
  choose md hmd0 hmd using fun i => exists_absCont (f i) (hf i) (half_pos hε)
  obtain ⟨η, hη0, hηs⟩ : ∃ η : ℕ → ℝ, η 0 = 1 ∧
      ∀ n, η (n + 1) = min (η n) (md (ci (η n / 2 / 2 ^ n))) :=
    ⟨fun n => Nat.rec 1 (fun n e => min e (md (ci (e / 2 / 2 ^ n)))) n, rfl, fun _ => rfl⟩
  have hηpos : ∀ n, 0 < η n := by
    intro n; induction n with
    | zero => rw [hη0]; exact one_pos
    | succ n ih => rw [hηs]; exact lt_min ih (hmd0 _)
  set j : ℕ → I := fun n => ci (η n / 2 / 2 ^ n) with hj
  set A : ℕ → Set Ω := fun n => cA (η n / 2 / 2 ^ n) with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => hcAm _
  have hPA : ∀ n, P (A n) ≤ ENNReal.ofReal (η n / 2 / 2 ^ n) := fun n =>
    hcAP _ (by have := hηpos n; positivity)
  have hηanti : Antitone η := antitone_nat_of_succ_le fun n => by rw [hηs]; exact min_le_left _ _
  have hηmd : ∀ n, η (n + 1) ≤ md (j n) := fun n => by rw [hηs]; exact min_le_right _ _
  set U : ℕ → Set Ω := fun m => ⋃ s, A (m + 1 + s) with hU
  have hUm : ∀ m, MeasurableSet (U m) := fun m => MeasurableSet.iUnion fun s => hAm _
  have hPU : ∀ m, P (U m) ≤ ENNReal.ofReal (η (m + 1)) := by
    intro m
    have hnn : ∀ s : ℕ, 0 ≤ η (m + 1) / 2 / 2 ^ s := fun s => by
      have := hηpos (m + 1); positivity
    calc P (U m) ≤ ∑' s, P (A (m + 1 + s)) := measure_iUnion_le _
      _ ≤ ∑' s, ENNReal.ofReal (η (m + 1) / 2 / 2 ^ s) := by
          refine ENNReal.tsum_le_tsum fun s => (hPA _).trans (ENNReal.ofReal_le_ofReal ?_)
          have h1 : η (m + 1 + s) ≤ η (m + 1) := hηanti (Nat.le_add_right _ _)
          have h2 : (2:ℝ) ^ s ≤ 2 ^ (m + 1 + s) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
          have h3 := hηpos (m + 1 + s)
          have h4 : (0:ℝ) < 2 ^ s := by positivity
          calc η (m + 1 + s) / 2 / 2 ^ (m + 1 + s) ≤ η (m + 1 + s) / 2 / 2 ^ s :=
                div_le_div_of_nonneg_left (by positivity) h4 h2
            _ ≤ η (m + 1) / 2 / 2 ^ s := by gcongr
      _ = ENNReal.ofReal (∑' s, η (m + 1) / 2 / 2 ^ s) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn (summable_geometric_two' _)).symm
      _ = ENNReal.ofReal (η (m + 1)) := by rw [tsum_geometric_two']
  refine ⟨j, fun m => A m \ U m, fun m => (hAm m).diff (hUm m), ?_, fun m => ?_⟩
  · have key : ∀ m m', m < m' → Disjoint (A m \ U m) (A m' \ U m') := by
      intro m m' hmm'
      refine Set.disjoint_left.2 fun ω hω hω' => hω.2 ?_
      refine Set.mem_iUnion.2 ⟨m' - (m + 1), ?_⟩
      rw [show m + 1 + (m' - (m + 1)) = m' by omega]
      exact hω'.1
    intro m m' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m m' h
    · exact (key m' m h).symm
  · show ε / 2 < ∫ ω in A m \ U m, f (j m) ω ∂P
    have hsub : A m ∩ U m ⊆ A m := Set.inter_subset_left
    have hdiff : A m \ U m = A m \ (A m ∩ U m) := (Set.sdiff_self_inter).symm
    rw [hdiff, setIntegral_sdiff ((hAm m).inter (hUm m)) (hf _).integrableOn hsub]
    have hsmall : |∫ ω in A m ∩ U m, f (j m) ω ∂P| ≤ ε / 2 :=
      (abs_setIntegral_le_of_subset _ (hf _) Set.inter_subset_right).trans
        (hmd _ _ (hUm m) ((hPU m).trans (ENNReal.ofReal_le_ofReal (hηmd m))))
    have hbig : ε < ∫ ω in A m, f (j m) ω ∂P := hcAint _
    have := (abs_le.1 hsmall).2
    linarith

/-! ### The gliding hump -/

theorem gliding_hump [IsFiniteMeasure P] (Z : ℕ → Ω → ℝ) (hZ : ∀ m, Integrable (Z m) P)
    (Y : Ω → ℝ) (hY : Integrable Y P) (D : ℕ → Set Ω) (hD : ∀ m, MeasurableSet (D m))
    (hdisj : Pairwise (Disjoint on D)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdiag : ∀ m, δ₀ < ∫ ω in D m, Z m ω ∂P)
    (hconv : ∀ E : Set Ω, MeasurableSet E →
      Tendsto (fun m => ∫ ω in E, Z m ω ∂P) atTop (𝓝 (∫ ω in E, Y ω ∂P))) : False := by
  set Tail : ℕ → Set Ω := fun N => ⋃ j, ⋃ (_ : N ≤ j), D j with hTail
  have hTm : ∀ N, MeasurableSet (Tail N) := fun N =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hD j
  have hTanti : Antitone Tail := fun N N' hNN' ω hω => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hω
    obtain ⟨hj', hωj⟩ := Set.mem_iUnion.1 hj
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hNN'.trans hj', hωj⟩⟩
  have hTinter : (⋂ N, Tail N) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    rw [Set.mem_iInter] at hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hω 0)
    obtain ⟨-, hωj⟩ := Set.mem_iUnion.1 hj
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 (hω (j + 1))
    obtain ⟨hjj', hωj'⟩ := Set.mem_iUnion.1 hj'
    exact Set.disjoint_left.1 (hdisj (show j ≠ j' by omega)) hωj hωj'
  have hT0 : Tendsto (fun N => P (Tail N)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P) (fun N => (hTm N).nullMeasurableSet) hTanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hTinter, measure_empty] at this
  have hTint : ∀ g : Ω → ℝ, Integrable g P →
      Tendsto (fun N => ∫ ω in Tail N, |g ω| ∂P) atTop (𝓝 0) := fun g hg =>
    hg.abs.tendsto_setIntegral_nhds_zero hT0
  have h8 : 0 < δ₀ / 8 := by positivity
  obtain ⟨N₀, hN₀⟩ := ((hTint Y hY).eventually (gt_mem_nhds h8)).exists
  set E : Finset ℕ → Set Ω := fun F => ⋃ j ∈ (F : Set ℕ), D j with hE
  have hEm : ∀ F, MeasurableSet (E F) := fun F => Finset.measurableSet_biUnion F fun j _ => hD j
  have hnext : ∀ (k : ℕ) (F : Finset ℕ), ∃ k', k < k' ∧
      |∫ ω in E F, Z k' ω ∂P - ∫ ω in E F, Y ω ∂P| < δ₀ / 8 ∧
      ∫ ω in Tail k', |Z k ω| ∂P < δ₀ / 8 := by
    intro k F
    have h1 : ∀ᶠ k' in atTop, |∫ ω in E F, Z k' ω ∂P - ∫ ω in E F, Y ω ∂P| < δ₀ / 8 := by
      have := (hconv (E F) (hEm F)).eventually (Metric.ball_mem_nhds _ h8)
      filter_upwards [this] with k' hk'
      rwa [Real.dist_eq] at hk'
    exact ((eventually_gt_atTop k).and (h1.and ((hTint (Z k) (hZ k)).eventually
      (gt_mem_nhds h8)))).exists
  choose nxt hnxt using hnext
  obtain ⟨sq, hsq0, hsqs⟩ : ∃ sq : ℕ → ℕ × Finset ℕ, sq 0 = (N₀, {N₀}) ∧
      ∀ r, sq (r + 1) = (nxt (sq r).1 (sq r).2, insert (nxt (sq r).1 (sq r).2) (sq r).2) :=
    ⟨fun r => Nat.rec (N₀, {N₀}) (fun _ p => (nxt p.1 p.2, insert (nxt p.1 p.2) p.2)) r,
      rfl, fun _ => rfl⟩
  set k : ℕ → ℕ := fun r => (sq r).1 with hk
  set F : ℕ → Finset ℕ := fun r => (sq r).2 with hF
  have hk0 : k 0 = N₀ := by simp [hk, hsq0]
  have hks : ∀ r, k (r + 1) = nxt (k r) (F r) := fun r => by simp [hk, hF, hsqs]
  have hFs : ∀ r, F (r + 1) = insert (k (r + 1)) (F r) := fun r => by simp [hk, hF, hsqs]
  have hF0 : F 0 = {N₀} := by simp [hF, hsq0]
  have hkmono : StrictMono k := strictMono_nat_of_lt_succ fun r => by
    rw [hks]; exact (hnxt _ _).1
  have hFmem : ∀ r j, j ∈ F r ↔ ∃ s ≤ r, k s = j := by
    intro r; induction r with
    | zero => intro j; simp [hF0, hk0, eq_comm]
    | succ r ih =>
      intro j
      rw [hFs, Finset.mem_insert, ih]
      constructor
      · rintro (h | ⟨s, hs, rfl⟩)
        · exact ⟨r + 1, le_rfl, h.symm⟩
        · exact ⟨s, by omega, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        rcases Nat.lt_or_ge s (r + 1) with h | h
        · exact Or.inr ⟨s, by omega, rfl⟩
        · exact Or.inl (by rw [show s = r + 1 by omega])
  have hkN₀ : ∀ r, N₀ ≤ k r := fun r => hk0 ▸ hkmono.monotone (Nat.zero_le r)
  set ET : Set Ω := ⋃ s, D (k s) with hET
  have hETm : MeasurableSet ET := MeasurableSet.iUnion fun s => hD _
  have hlim := (hconv ET hETm).comp hkmono.tendsto_atTop
  have hmain : ∀ q, 5 * δ₀ / 8 ≤ ∫ ω in ET, Z (k (q + 1)) ω ∂P - ∫ ω in ET, Y ω ∂P := by
    intro q
    set m := k (q + 1) with hm
    have hEF_sub : E (F q) ⊆ ET := by
      intro ω hω
      obtain ⟨j, hj, hωj⟩ := Set.mem_iUnion₂.1 hω
      obtain ⟨s, -, rfl⟩ := (hFmem q j).1 hj
      exact Set.mem_iUnion.2 ⟨s, hωj⟩
    have hDm_sub : D m ⊆ ET \ E (F q) := by
      intro ω hω
      refine ⟨Set.mem_iUnion.2 ⟨q + 1, hω⟩, fun hω' => ?_⟩
      obtain ⟨j, hj, hωj⟩ := Set.mem_iUnion₂.1 hω'
      obtain ⟨s, hs, rfl⟩ := (hFmem q j).1 hj
      have hne : k s ≠ m := (hkmono (show s < q + 1 by omega)).ne
      exact Set.disjoint_left.1 (hdisj hne) hωj hω
    have hW_sub : (ET \ E (F q)) \ D m ⊆ Tail (k (q + 2)) := by
      rintro ω ⟨⟨hωT, hωF⟩, hωm⟩
      obtain ⟨s, hωs⟩ := Set.mem_iUnion.1 hωT
      rcases Nat.lt_or_ge s (q + 2) with h | h
      · rcases Nat.lt_or_ge s (q + 1) with h' | h'
        · exact absurd (Set.mem_iUnion₂.2 ⟨k s, (hFmem q (k s)).2 ⟨s, by omega, rfl⟩, hωs⟩) hωF
        · exact absurd (by rw [show s = q + 1 by omega] at hωs; exact hωs) hωm
      · exact Set.mem_iUnion.2 ⟨k s, Set.mem_iUnion.2 ⟨hkmono.monotone h, hωs⟩⟩
    have hET_sub : ET ⊆ Tail N₀ := fun ω hω => by
      obtain ⟨s, hωs⟩ := Set.mem_iUnion.1 hω
      exact Set.mem_iUnion.2 ⟨k s, Set.mem_iUnion.2 ⟨hkN₀ s, hωs⟩⟩
    have I1 := setIntegral_sdiff (hEm (F q)) (hZ m).integrableOn hEF_sub
    have I2 := setIntegral_sdiff (hD m) (hZ m).integrableOn hDm_sub
    have I3 := setIntegral_sdiff (hEm (F q)) hY.integrableOn hEF_sub
    have B1 : |∫ ω in (ET \ E (F q)) \ D m, Z m ω ∂P| < δ₀ / 8 := by
      refine (abs_setIntegral_le_of_subset _ (hZ m) hW_sub).trans_lt ?_
      have := (hnxt (k (q + 1)) (F (q + 1))).2.2
      rwa [← hks] at this
    have B2 : |∫ ω in ET \ E (F q), Y ω ∂P| < δ₀ / 8 :=
      (abs_setIntegral_le_of_subset _ hY (Set.sdiff_subset.trans hET_sub)).trans_lt hN₀
    have B3 : |∫ ω in E (F q), Z m ω ∂P - ∫ ω in E (F q), Y ω ∂P| < δ₀ / 8 := by
      have := (hnxt (k q) (F q)).2.1
      rwa [← hks] at this
    have B4 := hdiag m
    rw [abs_lt] at B1 B2 B3
    linarith [B1.1, B2.2, B3.1]
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds _ h8))
  have h1 := hR (R + 1) (Nat.le_succ R)
  rw [Function.comp_apply, Real.dist_eq] at h1
  have h2 := hmain R
  have := (abs_lt.1 h1).2
  linarith

/-! ### Conclusion: relative weak sequential compactness implies u.i. -/

theorem relSeqCompact_neg {I : Type*} (X : I → Lp ℝ 1 P) (hX : RelSeqCompact P X) :
    RelSeqCompact P (fun i => -X i) := by
  intro u
  obtain ⟨Y, φ, hφ, hT⟩ := hX u
  refine ⟨toWeak P (-ofWeak P Y), φ, hφ, ?_⟩
  rw [tendsto_iff] at hT ⊢
  intro h
  simp only [ofWeak_toWeak, pairing_neg]
  exact (hT h).neg

theorem core_contradiction [IsProbabilityMeasure P] {I : Type*} (X : I → Lp ℝ 1 P)
    (hX : RelSeqCompact P X) {ε : ℝ} (hε : 0 < ε)
    (hbad : ∀ δ : ℝ, 0 < δ → ∃ i A, MeasurableSet A ∧ P A ≤ ENNReal.ofReal δ ∧
      ε < ∫ ω in A, X i ω ∂P) : False := by
  obtain ⟨j, B, hBm, hBd, hBint⟩ :=
    exists_disjoint_bad (fun i => ⇑(X i)) (fun i => L1.integrable_coeFn _) hε hbad
  obtain ⟨Y, φ, hφ, hT⟩ := hX j
  rw [tendsto_iff] at hT
  refine gliding_hump (fun m => ⇑(X (j (φ m)))) (fun m => L1.integrable_coeFn _)
    (⇑(ofWeak P Y)) (L1.integrable_coeFn _) (fun m => B (φ m)) (fun m => hBm _)
    (hBd.comp_of_injective hφ.injective) (half_pos hε) (fun m => hBint _) ?_
  intro E hE
  have := hT (indTest E hE)
  simp only [ofWeak_toWeak, pairing_indTest] at this
  exact this

/-- Necessity in Dunford–Pettis: a family of `L¹` which is relatively
sequentially compact for `σ(L¹,L^∞)` satisfies criterion (ii) of u.i. -/
theorem uiEpsDelta_of_relSeqCompact [IsProbabilityMeasure P] {I : Type*} (X : I → Lp ℝ 1 P)
    (hX : RelSeqCompact P X) : SourceUIEpsDelta P (fun i => ⇑(X i)) := by
  rw [uiEpsDelta_iff]
  refine ⟨bounded_of_relSeqCompact X hX, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  -- split each bad event according to the sign of `X i`
  have hsplit : ∀ δ : ℝ, 0 < δ → ∃ i A, MeasurableSet A ∧ P A ≤ ENNReal.ofReal δ ∧
      (ε / 2 < ∫ ω in A, X i ω ∂P ∨ ε / 2 < ∫ ω in A, (-X i) ω ∂P) := by
    intro δ hδ
    obtain ⟨A, hA, hPA, i, hi⟩ := hbad δ hδ
    set S : Set Ω := {ω | 0 ≤ X i ω}
    have hS : MeasurableSet S := measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable
    have hint := L1.integrable_coeFn (X i)
    have habs : ∫ ω in A, |X i ω| ∂P = ∫ ω in A ∩ S, X i ω ∂P + ∫ ω in A \ S, (-X i) ω ∂P := by
      rw [← integral_inter_add_sdiff hS hint.abs.integrableOn]
      congr 1
      · refine setIntegral_congr_fun (hA.inter hS) fun ω hω => abs_of_nonneg hω.2
      · have hneg := Lp.coeFn_neg (X i)
        refine (setIntegral_congr_fun (hA.diff hS) fun ω hω => abs_of_neg (not_le.1 hω.2)).trans ?_
        refine setIntegral_congr_ae (hA.diff hS) ?_
        filter_upwards [hneg] with ω hω _
        rw [hω]; rfl
    have hPA1 : P (A ∩ S) ≤ ENNReal.ofReal δ := (measure_mono Set.inter_subset_left).trans hPA
    have hPA2 : P (A \ S) ≤ ENNReal.ofReal δ := (measure_mono Set.sdiff_subset).trans hPA
    by_cases h : ε / 2 < ∫ ω in A ∩ S, X i ω ∂P
    · exact ⟨i, A ∩ S, hA.inter hS, hPA1, Or.inl h⟩
    · refine ⟨i, A \ S, hA.diff hS, hPA2, Or.inr ?_⟩
      linarith
  by_cases hpos : ∀ δ : ℝ, 0 < δ → ∃ i A, MeasurableSet A ∧ P A ≤ ENNReal.ofReal δ ∧
      ε / 2 < ∫ ω in A, X i ω ∂P
  · exact core_contradiction X hX (half_pos hε) hpos
  · push Not at hpos
    obtain ⟨δ₁, hδ₁, h₁⟩ := hpos
    refine core_contradiction (fun i => -X i) (relSeqCompact_neg X hX) (half_pos hε)
      fun δ hδ => ?_
    obtain ⟨i, A, hA, hPA, hor⟩ := hsplit (min δ δ₁) (lt_min hδ hδ₁)
    rcases hor with h | h
    · exact absurd h (not_lt.2 (h₁ i A hA (hPA.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))))
    · exact ⟨i, A, hA, hPA.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)), h⟩

end ProSto.Basics.DunfordPettis
