import PostMillenniumProblems.Analysis.DyadicBands

/-!
# Planar Kakeya Conjecture (`KakeyaConjecture 2`)

Proves `kakeya_conjecture_two : KakeyaConjecture 2` (`dimH K = 2` for every planar
Kakeya set `K ⊆ ℝ²`) by combining:
- `exists_finite_ball_cover_of_dimH_lt` (`HausdorffCover.lean`)
- `segParam_sum_ge_one` and `volume_bandUnion_inter_tube_ge` (`DyadicBands.lean`)
- `sum_volume_inter_tube_le`, `l2_tube_bound_of_hypotheses`, and `gridDir_ang_sum` (`CordobaTube.lean`)
-/

namespace PostMillenniumProblems.Analysis

open MeasureTheory
open scoped ENNReal

/-- Coset `a` (mod `2^(K_max - k)`) of the fine grid `Fin (gridN (2^{-(K_max+1)}))`. -/
noncomputable def cosetFinset (K_max k a : ℕ) : Finset (Fin (gridN ((1 / 2 : ℝ) ^ (K_max + 1)))) :=
  Finset.univ.filter (fun j => j.1 % 2 ^ (K_max - k) = a)

lemma cosetFinset_disjoint (K_max k : ℕ) :
    Set.PairwiseDisjoint (Finset.range (2 ^ (K_max - k)) : Set ℕ) (cosetFinset K_max k) := by
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun j hja hjb => ?_
  rw [cosetFinset, Finset.mem_filter] at hja hjb
  exact hab (hja.2.symm.trans hjb.2)

lemma cosetFinset_biUnion (K_max k : ℕ) :
    (Finset.range (2 ^ (K_max - k))).biUnion (cosetFinset K_max k) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_range, cosetFinset, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, _, _⟩; trivial
  · intro _; exact ⟨j.1 % 2 ^ (K_max - k), Nat.mod_lt _ (pow_pos (by norm_num) _), rfl⟩

lemma cosetFinset_card_le (K_max k a : ℕ) (hk : k ≤ K_max) :
    (cosetFinset K_max k a).card ≤ gridN ((1 / 2 : ℝ) ^ (k + 1)) + 1 := by
  let q := 2 ^ (K_max - k)
  have hq_pos : 0 < q := pow_pos (by norm_num) _
  let δ_min : ℝ := (1 / 2 : ℝ) ^ (K_max + 1)
  let δ_k : ℝ := (1 / 2 : ℝ) ^ (k + 1)
  have h_maps : Set.MapsTo (fun j : Fin (gridN δ_min) => j.1 / q)
      (cosetFinset K_max k a : Set (Fin (gridN δ_min)))
      (Finset.range (gridN δ_k + 1) : Set ℕ) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_range]
    have hj_lt : (j.1 : ℝ) < 2 * Real.pi / δ_min :=
      lt_of_lt_of_le (Nat.cast_lt.mpr j.2) (gridN_le (by positivity))
    have h_ratio : (2 * Real.pi / δ_min) / (q : ℝ) = 2 * Real.pi / δ_k := by
      dsimp only [δ_min, δ_k, q]
      have h_pow : (1 / 2 : ℝ) ^ (K_max + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (K_max - k) := by
        rw [← pow_add]
        congr 1; omega
      rw [h_pow]
      have hq_eq : (q : ℝ) * (1 / 2 : ℝ) ^ (K_max - k) = 1 := by
        dsimp only [q]; push_cast; rw [← mul_pow]; norm_num
      field_simp
      linarith [hq_eq]
    have h_div_lt : (j.1 / q : ℕ) < gridN δ_k + 1 := by
      have h1 : ((j.1 / q : ℕ) : ℝ) ≤ (j.1 : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
        exact_mod_cast Nat.div_mul_le_self j.1 q
      have h2 : (j.1 : ℝ) / (q : ℝ) < 2 * Real.pi / δ_k := by
        rw [← h_ratio]
        exact div_lt_div_of_pos_right hj_lt (Nat.cast_pos.mpr hq_pos)
      have h3 : 2 * Real.pi / δ_k < (gridN δ_k : ℝ) + 1 := by
        linarith [gridN_ge (by positivity : 0 < δ_k)]
      exact (@Nat.cast_lt ℝ _ _ _).mp (by push_cast; linarith)
    exact h_div_lt
  have h_inj : Set.InjOn (fun j : Fin (gridN δ_min) => j.1 / q)
      (cosetFinset K_max k a : Set (Fin (gridN δ_min))) := by
    intro j₁ hj₁ j₂ hj₂ h_eq
    rw [Finset.mem_coe, cosetFinset, Finset.mem_filter] at hj₁ hj₂
    apply Fin.ext
    have h1 := Nat.div_add_mod j₁.1 q
    have h2 := Nat.div_add_mod j₂.1 q
    dsimp only [q] at h1 h2 h_eq
    rw [hj₁.2, h_eq, ← hj₂.2] at h1
    exact h1.symm.trans h2
  calc (cosetFinset K_max k a).card
      ≤ (Finset.range (gridN δ_k + 1)).card :=
        Finset.card_le_card_of_injOn _ h_maps h_inj
    _ = gridN δ_k + 1 := Finset.card_range _

lemma coset_l2_density_bound {M : ℕ} (c : Fin M → Fin 2 → ℝ) (r : Fin M → ℝ)
    (hr : ∀ i, 0 ≤ r i) (K_max k a : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ K_max)
    (x : Fin (gridN ((1 / 2 : ℝ) ^ (K_max + 1))) → Fin 2 → ℝ) :
    let δ_min : ℝ := (1 / 2 : ℝ) ^ (K_max + 1)
    let δ_k : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    let C_k := cosetFinset K_max k a
    ∑ j ∈ C_k, δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal ≤
      δ_k + Real.sqrt (volume (bandUnion 2 c r k)).toReal *
        Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) *
          ((gridN δ_k : ℝ) * (6 * δ_k))) := by
  intro δ_min δ_k C_k
  let q := 2 ^ (K_max - k)
  have hq_pos : 0 < q := pow_pos (by norm_num) _
  have hδ_k0 : 0 < δ_k := by positivity
  have hδ_k1 : δ_k < 1 / 4 := by
    dsimp only [δ_k]
    have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  let C_main := C_k.filter (fun j => j.1 / q < gridN δ_k)
  let C_tail := C_k.filter (fun j => gridN δ_k ≤ j.1 / q)
  have h_split : C_k = C_main ∪ C_tail := by
    ext j
    simp only [C_main, C_tail, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      rcases lt_or_ge (j.1 / q) (gridN δ_k) with h | h <;> [left; right] <;> exact ⟨hj, h⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have h_disj : Disjoint C_main C_tail := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [C_main, C_tail, Finset.mem_filter] at hj1 hj2
    omega
  have h_tail_card : C_tail.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    simp only [C_tail, C_k, cosetFinset, Finset.mem_filter] at hj₁ hj₂
    have h_lt1 : j₁.1 / q < gridN δ_k + 1 := by
      have hj_lt : (j₁.1 : ℝ) < 2 * Real.pi / δ_min :=
        lt_of_lt_of_le (Nat.cast_lt.mpr j₁.2) (gridN_le (by positivity))
      have h_ratio : (2 * Real.pi / δ_min) / (q : ℝ) = 2 * Real.pi / δ_k := by
        dsimp only [δ_min, δ_k, q]
        have h_pow : (1 / 2 : ℝ) ^ (K_max + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (K_max - k) := by
          rw [← pow_add]; congr 1; omega
        rw [h_pow]
        have hq_eq : (q : ℝ) * (1 / 2 : ℝ) ^ (K_max - k) = 1 := by
          dsimp only [q]; push_cast; rw [← mul_pow]; norm_num
        field_simp; linarith [hq_eq]
      have h1 : ((j₁.1 / q : ℕ) : ℝ) ≤ (j₁.1 : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
        exact_mod_cast Nat.div_mul_le_self j₁.1 q
      have h2 : (j₁.1 : ℝ) / (q : ℝ) < 2 * Real.pi / δ_k := by
        rw [← h_ratio]; exact div_lt_div_of_pos_right hj_lt (Nat.cast_pos.mpr hq_pos)
      have h3 : 2 * Real.pi / δ_k < (gridN δ_k : ℝ) + 1 := by
        linarith [gridN_ge (by positivity : 0 < δ_k)]
      exact (@Nat.cast_lt ℝ _ _ _).mp (by push_cast; linarith)
    have h_lt2 : j₂.1 / q < gridN δ_k + 1 := by
      have hj_lt : (j₂.1 : ℝ) < 2 * Real.pi / δ_min :=
        lt_of_lt_of_le (Nat.cast_lt.mpr j₂.2) (gridN_le (by positivity))
      have h_ratio : (2 * Real.pi / δ_min) / (q : ℝ) = 2 * Real.pi / δ_k := by
        dsimp only [δ_min, δ_k, q]
        have h_pow : (1 / 2 : ℝ) ^ (K_max + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (K_max - k) := by
          rw [← pow_add]; congr 1; omega
        rw [h_pow]
        have hq_eq : (q : ℝ) * (1 / 2 : ℝ) ^ (K_max - k) = 1 := by
          dsimp only [q]; push_cast; rw [← mul_pow]; norm_num
        field_simp; linarith [hq_eq]
      have h1 : ((j₂.1 / q : ℕ) : ℝ) ≤ (j₂.1 : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
        exact_mod_cast Nat.div_mul_le_self j₂.1 q
      have h2 : (j₂.1 : ℝ) / (q : ℝ) < 2 * Real.pi / δ_k := by
        rw [← h_ratio]; exact div_lt_div_of_pos_right hj_lt (Nat.cast_pos.mpr hq_pos)
      have h3 : 2 * Real.pi / δ_k < (gridN δ_k : ℝ) + 1 := by
        linarith [gridN_ge (by positivity : 0 < δ_k)]
      exact (@Nat.cast_lt ℝ _ _ _).mp (by push_cast; linarith)
    have h_eq : j₁.1 / q = j₂.1 / q := by omega
    apply Fin.ext
    have h1 := Nat.div_add_mod j₁.1 q
    have h2 := Nat.div_add_mod j₂.1 q
    dsimp only [q] at h1 h2 h_eq
    rw [hj₁.1.2, h_eq, ← hj₂.1.2] at h1
    exact h1.symm.trans h2
  have h_tail_le :
      ∑ j ∈ C_tail, δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal ≤
        δ_k := by
    calc ∑ j ∈ C_tail, δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal
        ≤ ∑ _j ∈ C_tail, δ_k * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          gcongr
          exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
            (by simpa using segParam_volume_le_one (x j) (gridDir δ_min j) (bandUnion 1 c r k))
      _ = (C_tail.card : ℝ) * δ_k := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * δ_k := by gcongr; exact_mod_cast h_tail_card
      _ = δ_k := one_mul _
  have h_main_le :
      ∑ j ∈ C_main, δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal ≤
        Real.sqrt (volume (bandUnion 2 c r k)).toReal *
          Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k))) := by
    let T : C_main → Set (Fin 2 → ℝ) := fun j => tube δ_k (x j.1) (gridDir δ_min j.1)
    have hT_meas : ∀ j : C_main, MeasurableSet (T j) := fun j => tube_measurable _ _ _
    have hT_fin : ∀ j : C_main, volume (T j) ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (volume_tube_le (x j.1) (gridDir δ_min j.1) (gridDir_unit δ_min j.1) δ_k hδ_k0 hδ_k1)
    have hF_fin : volume (bandUnion 2 c r k) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (volume_bandUnion_le 2 (by norm_num) c r hr k)
    let φ : C_main → Fin (gridN δ_k) := fun j => ⟨j.1.1 / q, (Finset.mem_filter.mp j.2).2⟩
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ h_eq
      have hj₁ := Finset.mem_filter.mp (Finset.mem_filter.mp j₁.2).1
      have hj₂ := Finset.mem_filter.mp (Finset.mem_filter.mp j₂.2).1
      have h_div : j₁.1.1 / q = j₂.1.1 / q := congrArg Fin.val h_eq
      apply Subtype.ext; apply Fin.ext
      have h1 := Nat.div_add_mod j₁.1.1 q
      have h2 := Nat.div_add_mod j₂.1.1 q
      dsimp only [q] at h1 h2 h_div
      rw [hj₁.2, h_div, ← hj₂.2] at h1
      exact h1.symm.trans h2
    have h_det_eq : ∀ j₁ j₂ : C_main,
        |det2 (gridDir δ_min j₁.1) (gridDir δ_min j₂.1)| =
          |det2 (gridDir δ_k (φ j₁)) (gridDir δ_k (φ j₂))| := by
      intro j₁ j₂
      rw [gridDir, gridDir, gridDir, gridDir, det2_dirVec, det2_dirVec]
      have hj₁ := Finset.mem_filter.mp (Finset.mem_filter.mp j₁.2).1
      have hj₂ := Finset.mem_filter.mp (Finset.mem_filter.mp j₂.2).1
      have h1 : (j₁.1.1 : ℝ) = (q : ℝ) * ((φ j₁).1 : ℝ) + (a : ℝ) := by
        have := Nat.div_add_mod j₁.1.1 q
        dsimp only [q] at this
        rw [hj₁.2] at this
        exact_mod_cast this.symm
      have h2 : (j₂.1.1 : ℝ) = (q : ℝ) * ((φ j₂).1 : ℝ) + (a : ℝ) := by
        have := Nat.div_add_mod j₂.1.1 q
        dsimp only [q] at this
        rw [hj₂.2] at this
        exact_mod_cast this.symm
      have hq_d : (q : ℝ) * (δ_min / 2) = δ_k / 2 := by
        dsimp only [δ_min, δ_k, q]
        have h_pow : (1 / 2 : ℝ) ^ (K_max + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (K_max - k) := by
          rw [← pow_add]; congr 1; omega
        rw [h_pow]
        have hq_eq : (q : ℝ) * (1 / 2 : ℝ) ^ (K_max - k) = 1 := by
          dsimp only [q]; push_cast; rw [← mul_pow]; norm_num
        rw [show (q : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (K_max - k) / 2) =
            ((q : ℝ) * (1 / 2 : ℝ) ^ (K_max - k)) * ((1 / 2 : ℝ) ^ (k + 1) / 2) by ring,
          hq_eq, one_mul]
      have h_diff : (j₂.1.1 : ℝ) * (δ_min / 2) - (j₁.1.1 : ℝ) * (δ_min / 2) =
          ((φ j₂).1 : ℝ) * (δ_k / 2) - ((φ j₁).1 : ℝ) * (δ_k / 2) := by
        rw [h1, h2]
        calc ((q : ℝ) * ((φ j₂).1 : ℝ) + a) * (δ_min / 2) -
              ((q : ℝ) * ((φ j₁).1 : ℝ) + a) * (δ_min / 2)
            = ((φ j₂).1 : ℝ) * ((q : ℝ) * (δ_min / 2)) -
              ((φ j₁).1 : ℝ) * ((q : ℝ) * (δ_min / 2)) := by ring
          _ = ((φ j₂).1 : ℝ) * (δ_k / 2) - ((φ j₁).1 : ℝ) * (δ_k / 2) := by rw [hq_d]
      rw [h_diff]
    have h_ang : ∀ i : C_main,
        ∑ j ∈ Finset.univ.erase i, (|det2 (gridDir δ_min i.1) (gridDir δ_min j.1)|)⁻¹ ≤
          (32 / δ_k) * Real.log (8 * Real.pi / δ_k) := by
      intro i
      calc ∑ j ∈ Finset.univ.erase i, (|det2 (gridDir δ_min i.1) (gridDir δ_min j.1)|)⁻¹
          = ∑ j ∈ Finset.univ.erase i, (|det2 (gridDir δ_k (φ i)) (gridDir δ_k (φ j))|)⁻¹ := by
            refine Finset.sum_congr rfl fun j _ => by rw [h_det_eq i j]
        _ = ∑ m ∈ (Finset.univ.erase i).image φ,
              (|det2 (gridDir δ_k (φ i)) (gridDir δ_k m)|)⁻¹ := by
            rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
        _ ≤ ∑ m ∈ Finset.univ.erase (φ i),
              (|det2 (gridDir δ_k (φ i)) (gridDir δ_k m)|)⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              rw [Finset.mem_image] at hm
              rcases hm with ⟨j, hj, rfl⟩
              exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (hφ_inj h),
                Finset.mem_univ _⟩
            · intro _ _ _; positivity
        _ ≤ (32 / δ_k) * Real.log (8 * Real.pi / δ_k) := gridDir_ang_sum hδ_k0 hδ_k1 (φ i)
    have h_det_ne : ∀ i j : C_main, i ≠ j → det2 (gridDir δ_min i.1) (gridDir δ_min j.1) ≠ 0 := by
      intro i j hij
      rw [← abs_ne_zero, h_det_eq i j, abs_ne_zero]
      exact gridDir_det_ne_zero hδ_k0 (φ i) (φ j) (fun h => hij (hφ_inj h))
    have hL2 := l2_tube_bound_of_hypotheses δ_k hδ_k0 hδ_k1 (fun j : C_main => gridDir δ_min j.1)
      (fun j : C_main => x j.1) (fun j => gridDir_unit δ_min j.1) h_det_ne h_ang
    have h_dens := sum_volume_inter_tube_le (bandUnion 2 c r k)
      (bandUnion_measurable 2 c r k) hF_fin T hT_meas hT_fin hL2
    have h_lhs : ∑ j ∈ C_main, δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal ≤
        ∑ j : C_main, (volume (bandUnion 2 c r k ∩ T j)).toReal := by
      rw [← Finset.sum_coe_sort C_main]
      refine Finset.sum_le_sum fun j _ => ?_
      have h_le := volume_bandUnion_inter_tube_ge c r k (x j.1) (gridDir δ_min j.1)
        (gridDir_unit δ_min j.1)
      exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top hF_fin
        (measure_mono Set.inter_subset_left))).mp h_le
    have h_rhs : ∑ j : C_main, (volume (T j)).toReal ≤ (gridN δ_k : ℝ) * (6 * δ_k) := by
      have h_each : ∀ j : C_main, (volume (T j)).toReal ≤ 6 * δ_k := fun j =>
        ENNReal.toReal_le_of_le_ofReal (by linarith)
          (volume_tube_le (x j.1) (gridDir δ_min j.1) (gridDir_unit δ_min j.1) δ_k hδ_k0 hδ_k1)
      have h_card : C_main.card ≤ gridN δ_k := by
        calc C_main.card = (C_main.image (fun j : Fin (gridN δ_min) => j.1 / q)).card := by
              rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h => by
                have := hφ_inj (a₁ := ⟨j₁, hj₁⟩) (a₂ := ⟨j₂, hj₂⟩) (Fin.ext h)
                exact congrArg Subtype.val this)]
          _ ≤ (Finset.range (gridN δ_k)).card := by
              apply Finset.card_le_card
              intro m hm
              rw [Finset.mem_image] at hm
              rcases hm with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          _ = gridN δ_k := Finset.card_range _
      calc ∑ j : C_main, (volume (T j)).toReal
          ≤ ∑ _j : C_main, (6 * δ_k) := Finset.sum_le_sum fun j _ => h_each j
        _ = (C_main.card : ℝ) * (6 * δ_k) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (gridN δ_k : ℝ) * (6 * δ_k) := by gcongr
    calc ∑ j ∈ C_main, δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal
        ≤ ∑ j : C_main, (volume (bandUnion 2 c r k ∩ T j)).toReal := h_lhs
      _ ≤ Real.sqrt (volume (bandUnion 2 c r k)).toReal *
            Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ∑ j : C_main, (volume (T j)).toReal) :=
          h_dens
      _ ≤ Real.sqrt (volume (bandUnion 2 c r k)).toReal *
            Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k))) := by
          have h_log_pos : 0 ≤ Real.log (8 * Real.pi / δ_k) :=
            Real.log_nonneg (by rw [one_le_div hδ_k0]; linarith [Real.two_le_pi])
          gcongr
  rw [h_split, Finset.sum_union h_disj]
  linarith

theorem kakeya_conjecture_two : KakeyaConjecture 2 := by
  intro K hK
  refine le_antisymm (dimH_kakeya_le 2 K hK) ?_
  by_contra h_lt
  push Not at h_lt
  have h_one_le : (1 : ℝ≥0∞) ≤ dimH K := by
    simpa using one_le_dimH_kakeya 2 (by norm_num) K hK
  have h_ne_top : dimH K ≠ ⊤ := ne_top_of_lt h_lt
  have h_toReal_lt : (dimH K).toReal < 2 :=
    (ENNReal.toReal_lt_toReal h_ne_top (by norm_num)).mpr h_lt
  have h_one_le_real : 1 ≤ (dimH K).toReal :=
    (ENNReal.toReal_le_toReal (by norm_num) h_ne_top).mpr h_one_le
  set s : ℝ := ((dimH K).toReal + 2) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  have hs2 : s < 2 := by dsimp only [s]; linarith
  have hdim_lt : dimH K < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal h_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp only [s]; linarith)
  -- Explicit convergent geometric bound for `∑ k ≥ 2, √(1 + 144 * (k + 4)) * (1/2)^(k*(2-s)/2)`:
  let ρ : ℝ := (1 / 2 : ℝ) ^ ((2 - s) / 2)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  -- Since `√(1 + 144*(k+4)) ≤ 13 * (k + 4)`, we can use `∑' k, (k + 4) * ρ ^ k` or simply
  -- bound `∑ k ≥ 2, 13 * (k + 4) * ρ^k` by a finite constant `C_s`.
  have h_summable : Summable (fun k : ℕ => (k + 4 : ℝ) * ρ ^ k) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * ρ ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [Real.norm_eq_abs, abs_of_pos hρ_pos] using hρ_lt)
    have h2 : Summable (fun k : ℕ => (4 : ℝ) * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ_pos.le hρ_lt).mul_left 4
    simpa [add_mul, pow_one] using h1.add h2
  set S_geom : ℝ := ∑' k : ℕ, (k + 4 : ℝ) * ρ ^ k
  have hS_pos : 0 < S_geom := by
    have h0 : 0 < (0 + 4 : ℝ) * ρ ^ 0 := by norm_num
    exact lt_of_lt_of_le h0 (h_summable.le_tsum 0 fun k _ => by positivity)
  set C_s : ℝ := 600 * S_geom
  have hC_pos : 0 < C_s := by positivity
  set ε : ℝ := 1 / (4 * C_s ^ 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨M, c, r, hr_bd, hK_cov, h_sum_lt⟩ :=
    exists_finite_ball_cover_of_dimH_lt hK.1 (by linarith) hdim_lt (by norm_num : (0 : ℝ) < 1 / 4) hε_pos
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => (hr_bd i).1.le
  have h_band_ex : ∀ i : Fin M, ∃ k : ℕ, 2 ≤ k ∧ i ∈ dyadicBand r k :=
    fun i => exists_dyadicBand_mem r i (hr_bd i).1 (hr_bd i).2
  choose k_of hk2_of hmem_of using h_band_ex
  let K_max : ℕ := max 2 (Finset.univ.sup k_of)
  have hk_le_Kmax : ∀ i : Fin M, k_of i ≤ K_max := fun i =>
    le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
  let δ_min : ℝ := (1 / 2 : ℝ) ^ (K_max + 1)
  have hδ_min_pos : 0 < δ_min := by positivity
  have hN_min_pos : 0 < gridN δ_min := gridN_pos hδ_min_pos (by
    dsimp only [δ_min]
    have h1 : (1 / 2 : ℝ) ^ (K_max + 1) ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith)
  choose x hx_mem using fun j : Fin (gridN δ_min) =>
    hK.2 (gridDir δ_min j) (by rw [Fin.sum_univ_two]; exact gridDir_unit δ_min j)
  have h_seg_cov : ∀ j : Fin (gridN δ_min),
      seg (x j) (gridDir δ_min j) ⊆ ⋃ k ∈ Finset.Icc 2 K_max, bandUnion 1 c r k := by
    intro j y hy
    rcases hy with ⟨t, ht0, ht1, rfl⟩
    have hyK : x j + t • gridDir δ_min j ∈ K := hx_mem j t ht0 ht1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hK_cov hyK)
    refine Set.mem_iUnion₂.mpr ⟨k_of i, Finset.mem_Icc.mpr ⟨hk2_of i, hk_le_Kmax i⟩, ?_⟩
    rw [bandUnion, Set.mem_iUnion₂]
    exact ⟨i, hmem_of i, by rwa [one_mul]⟩
  have h_avg_ge : 1 ≤ (gridN δ_min : ℝ)⁻¹ *
      ∑ k ∈ Finset.Icc 2 K_max,
        ∑ j : Fin (gridN δ_min), (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal := by
    have h_each : ∀ j : Fin (gridN δ_min),
        1 ≤ ∑ k ∈ Finset.Icc 2 K_max,
          (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal :=
      fun j => segParam_sum_ge_one (x j) (gridDir δ_min j) (Finset.Icc 2 K_max)
        (bandUnion 1 c r) (h_seg_cov j)
    calc (1 : ℝ) = (gridN δ_min : ℝ)⁻¹ * ∑ _j : Fin (gridN δ_min), (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, (Nat.cast_pos.mpr hN_min_pos).ne']
      _ ≤ (gridN δ_min : ℝ)⁻¹ * ∑ j : Fin (gridN δ_min), ∑ k ∈ Finset.Icc 2 K_max,
            (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal := by
          gcongr with j
          exact h_each j
      _ = (gridN δ_min : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 2 K_max,
            ∑ j : Fin (gridN δ_min), (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal := by
          rw [Finset.sum_comm]
  have h_band_bound : ∀ k ∈ Finset.Icc 2 K_max,
      (gridN δ_min : ℝ)⁻¹ *
        ∑ j : Fin (gridN δ_min), (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal ≤
        (1 / 2 : ℝ) ^ (k + 1) + 300 * (k + 6 : ℝ) * ρ ^ k * Real.sqrt ε := by
    intro k hk_mem
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hk_le : k ≤ K_max := (Finset.mem_Icc.mp hk_mem).2
    let δ_k : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    have hδ_k_pos : 0 < δ_k := by positivity
    have h_coset_sum :
        ∑ j : Fin (gridN δ_min), δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal ≤
          (2 ^ (K_max - k) : ℝ) * (δ_k + Real.sqrt (volume (bandUnion 2 c r k)).toReal *
            Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k)))) := by
      rw [← cosetFinset_biUnion K_max k,
        Finset.sum_biUnion (fun a ha b hb hab => cosetFinset_disjoint K_max k ha hb hab)]
      calc ∑ a ∈ Finset.range (2 ^ (K_max - k)),
            ∑ j ∈ cosetFinset K_max k a,
              δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal
          ≤ ∑ _a ∈ Finset.range (2 ^ (K_max - k)),
              (δ_k + Real.sqrt (volume (bandUnion 2 c r k)).toReal *
                Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k)))) :=
            Finset.sum_le_sum fun a _ => coset_l2_density_bound c r hr_nonneg K_max k a hk2 hk_le x
        _ = (2 ^ (K_max - k) : ℝ) * (δ_k + Real.sqrt (volume (bandUnion 2 c r k)).toReal *
              Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h_ratio_le : (2 ^ (K_max - k) : ℝ) / (δ_k * (gridN δ_min : ℝ)) ≤ 1 := by
      have h_pow : δ_min * (2 ^ (K_max - k) : ℝ) = δ_k := by
        dsimp only [δ_min, δ_k]
        rw [show (1 / 2 : ℝ) ^ (K_max + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (K_max - k) by
          rw [← pow_add]; congr 1; omega]
        have hq_eq : (1 / 2 : ℝ) ^ (K_max - k) * (2 ^ (K_max - k) : ℝ) = 1 := by
          rw [← mul_pow]; norm_num
        rw [mul_assoc, hq_eq, mul_one]
      have h_Nmin_ge : 2 * Real.pi - δ_min ≤ δ_min * (gridN δ_min : ℝ) := by
        have h1 := gridN_ge hδ_min_pos
        have h2 := mul_lt_mul_of_pos_left h1 hδ_min_pos
        have h3 : δ_min * (2 * Real.pi / δ_min - 1) = 2 * Real.pi - δ_min := by field_simp
        linarith
      have h_pi : 1 ≤ δ_min * (gridN δ_min : ℝ) := by
        have h_dm : δ_min ≤ 1 / 8 := by
          dsimp only [δ_min]
          have h18 : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
          rw [h18]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [Real.two_le_pi]
      have hN_min_real : (0 : ℝ) < gridN δ_min := Nat.cast_pos.mpr hN_min_pos
      rw [div_le_one (by positivity)]
      calc (2 ^ (K_max - k) : ℝ)
          ≤ (2 ^ (K_max - k) : ℝ) * (δ_min * (gridN δ_min : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h_pi
        _ = δ_k * (gridN δ_min : ℝ) := by
            rw [← mul_assoc, mul_comm (2 ^ (K_max - k) : ℝ) δ_min, h_pow]
    have h_band_vol : (volume (bandUnion 2 c r k)).toReal ≤ 8 * ρ ^ (2 * k) * ε := by
      have h_le := volume_bandUnion_le 2 (by norm_num) c r hr_nonneg k
      have h_real : (volume (bandUnion 2 c r k)).toReal ≤ ∑ i ∈ dyadicBand r k, 4 * (2 * r i) ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ => by positivity) h_le
      have h_each : ∀ i ∈ dyadicBand r k,
          4 * (2 * r i) ^ 2 ≤ 8 * ρ ^ (2 * k) * (2 * r i) ^ s := by
        intro i hi
        have hri_lt : r i < (1 / 2 : ℝ) ^ k := (Finset.mem_filter.mp hi).2.2
        have h2r_pos : 0 < 2 * r i := by linarith [(hr_bd i).1]
        have h_rpow : (2 * r i) ^ (2 - s) ≤ (2 * (1 / 2 : ℝ) ^ k) ^ (2 - s) :=
          Real.rpow_le_rpow h2r_pos.le (by linarith) (by linarith)
        have h_split : (2 * r i) ^ (2 : ℝ) = (2 * r i) ^ (2 - s) * (2 * r i) ^ s := by
          rw [← Real.rpow_add h2r_pos]; congr 1; ring
        have h_rho2 : ρ ^ (2 * k) = ((1 / 2 : ℝ) ^ k) ^ (2 - s) := by
          dsimp only [ρ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        have h_2_le : (2 : ℝ) ^ (2 - s) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 2 - s ≤ 1)
          simpa using this
        calc 4 * (2 * r i) ^ 2
            = 4 * (2 * r i) ^ (2 : ℝ) := by norm_cast
          _ = 4 * ((2 * r i) ^ (2 - s) * (2 * r i) ^ s) := by rw [h_split]
          _ ≤ 4 * ((2 * (1 / 2 : ℝ) ^ k) ^ (2 - s) * (2 * r i) ^ s) := by gcongr
          _ = 4 * (((2 : ℝ) ^ (2 - s) * ((1 / 2 : ℝ) ^ k) ^ (2 - s)) * (2 * r i) ^ s) := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
          _ ≤ 4 * ((2 * ρ ^ (2 * k)) * (2 * r i) ^ s) := by
              rw [← h_rho2]; gcongr
          _ = 8 * ρ ^ (2 * k) * (2 * r i) ^ s := by ring
      calc (volume (bandUnion 2 c r k)).toReal
          ≤ ∑ i ∈ dyadicBand r k, 4 * (2 * r i) ^ 2 := h_real
        _ ≤ ∑ i ∈ dyadicBand r k, 8 * ρ ^ (2 * k) * (2 * r i) ^ s :=
            Finset.sum_le_sum h_each
        _ = 8 * ρ ^ (2 * k) * ∑ i ∈ dyadicBand r k, (2 * r i) ^ s := by rw [← Finset.mul_sum]
        _ ≤ 8 * ρ ^ (2 * k) * ∑ i : Fin M, (2 * r i) ^ s :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun i _ _ => Real.rpow_nonneg (by linarith [(hr_bd i).1]) s))
              (by positivity)
        _ ≤ 8 * ρ ^ (2 * k) * ε := by gcongr
    have h_sqrt_vol : Real.sqrt (volume (bandUnion 2 c r k)).toReal ≤ 3 * ρ ^ k * Real.sqrt ε := by
      calc Real.sqrt (volume (bandUnion 2 c r k)).toReal
          ≤ Real.sqrt (9 * ρ ^ (2 * k) * ε) := by
            apply Real.sqrt_le_sqrt
            have : 0 ≤ ρ ^ (2 * k) * ε := by positivity
            linarith [h_band_vol]
        _ = Real.sqrt ((3 * ρ ^ k) ^ 2 * ε) := by
            congr 1; rw [mul_pow, ← pow_mul]; ring
        _ = 3 * ρ ^ k * Real.sqrt ε := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h_log_le : Real.log (8 * Real.pi / δ_k) ≤ (k + 6 : ℝ) := by
      have h_le_pow : 8 * Real.pi / δ_k ≤ (2 : ℝ) ^ (k + 6) := by
        dsimp only [δ_k]
        have hpi := Real.pi_lt_four
        have h_eq : (2 : ℝ) ^ (k + 6) = 32 * 2 ^ (k + 1) := by ring
        rw [div_eq_mul_inv, one_div, inv_pow, inv_inv, h_eq]
        have h_pow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        nlinarith
      calc Real.log (8 * Real.pi / δ_k)
          ≤ Real.log ((2 : ℝ) ^ (k + 6)) := Real.log_le_log (by positivity) h_le_pow
        _ = (k + 6 : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (k + 6 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
        _ = (k + 6 : ℝ) := mul_one _
    have h_gridN_le : (gridN δ_k : ℝ) * (6 * δ_k) ≤ 48 := by
      have h1 : (gridN δ_k : ℝ) ≤ 2 * Real.pi / δ_k := gridN_le hδ_k_pos
      have h2 : (gridN δ_k : ℝ) * (6 * δ_k) ≤ (2 * Real.pi / δ_k) * (6 * δ_k) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (2 * Real.pi / δ_k) * (6 * δ_k) = 12 * Real.pi := by field_simp; ring
      linarith [Real.pi_lt_four, h2, h3]
    have h_sqrt_log : Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k))) ≤
        100 * (k + 6 : ℝ) := by
      have h_log_pos : 0 ≤ Real.log (8 * Real.pi / δ_k) := by
        apply Real.log_nonneg
        rw [one_le_div hδ_k_pos]
        have h_dk_le : δ_k ≤ 1 / 8 := by
          dsimp only [δ_k]
          have h18 : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
          rw [h18]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [Real.two_le_pi]
      calc Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k)))
          ≤ Real.sqrt ((1 + 144 * (k + 6 : ℝ)) * 48) := by
            apply Real.sqrt_le_sqrt
            exact mul_le_mul (by linarith [h_log_le]) h_gridN_le (by positivity) (by positivity)
        _ ≤ Real.sqrt ((100 * (k + 6 : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have hk_pos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith
        _ = 100 * (k + 6 : ℝ) := Real.sqrt_sq (by positivity)
    have h_lhs_eq : (gridN δ_min : ℝ)⁻¹ *
          ∑ j : Fin (gridN δ_min), (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal =
        (δ_k * (gridN δ_min : ℝ))⁻¹ *
          ∑ j : Fin (gridN δ_min), δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal := by
      rw [← Finset.mul_sum]
      field_simp
    rw [h_lhs_eq]
    calc (δ_k * (gridN δ_min : ℝ))⁻¹ *
          ∑ j : Fin (gridN δ_min), δ_k * (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal
        ≤ (δ_k * (gridN δ_min : ℝ))⁻¹ * ((2 ^ (K_max - k) : ℝ) * (δ_k + Real.sqrt (volume (bandUnion 2 c r k)).toReal *
            Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k))))) := by
          gcongr
      _ = ((2 ^ (K_max - k) : ℝ) / (δ_k * (gridN δ_min : ℝ))) *
            (δ_k + Real.sqrt (volume (bandUnion 2 c r k)).toReal *
              Real.sqrt ((1 + 144 * Real.log (8 * Real.pi / δ_k)) * ((gridN δ_k : ℝ) * (6 * δ_k)))) := by
          ring
      _ ≤ 1 * (δ_k + (3 * ρ ^ k * Real.sqrt ε) * (100 * (k + 6 : ℝ))) := by gcongr
      _ = (1 / 2 : ℝ) ^ (k + 1) + 300 * (k + 6 : ℝ) * ρ ^ k * Real.sqrt ε := by
          dsimp only [δ_k]; ring
  have h_final : 1 ≤ (1 / 4 : ℝ) + C_s * Real.sqrt ε := by
    have h_geom_half : ∑ k ∈ Finset.Icc 2 K_max, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
      have h_sub : Finset.Icc 2 K_max ⊆ Finset.range (K_max + 1) := by
        intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      have h_01 : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 K_max) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
        rw [Finset.mem_Icc] at hk2
        omega
      have h_union : ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 K_max ⊆ Finset.range (K_max + 1) := by
        intro k hk
        rw [Finset.mem_union] at hk
        rcases hk with hk | hk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rw [Finset.mem_range]; omega
        · exact h_sub hk
      have h_sum_le : ∑ k ∈ ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 K_max, (1 / 2 : ℝ) ^ (k + 1) ≤
          ∑ k ∈ Finset.range (K_max + 1), (1 / 2 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg h_union (fun _ _ _ => by positivity)
      rw [Finset.sum_union h_01] at h_sum_le
      have h_01_val : ∑ k ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ) ^ (k + 1) = 3 / 4 := by
        norm_num [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      have h_eq : ∑ k ∈ Finset.range (K_max + 1), (1 / 2 : ℝ) ^ (k + 1) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range (K_max + 1), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h_eq, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)] at h_sum_le
      have h_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (K_max + 1) := by positivity
      have h_simp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (K_max + 1) - 1) / (1 / 2 - 1)) =
          1 - (1 / 2 : ℝ) ^ (K_max + 1) := by ring
      rw [h_simp, h_01_val] at h_sum_le
      linarith
    calc (1 : ℝ) ≤ (gridN δ_min : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 2 K_max,
            ∑ j : Fin (gridN δ_min), (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal :=
          h_avg_ge
      _ = ∑ k ∈ Finset.Icc 2 K_max, (gridN δ_min : ℝ)⁻¹ *
            ∑ j : Fin (gridN δ_min), (volume (segParam (x j) (gridDir δ_min j) (bandUnion 1 c r k))).toReal := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 2 K_max, ((1 / 2 : ℝ) ^ (k + 1) + 300 * (k + 6 : ℝ) * ρ ^ k * Real.sqrt ε) :=
          Finset.sum_le_sum h_band_bound
      _ = (∑ k ∈ Finset.Icc 2 K_max, (1 / 2 : ℝ) ^ (k + 1)) +
            (300 * ∑ k ∈ Finset.Icc 2 K_max, (k + 6 : ℝ) * ρ ^ k) * Real.sqrt ε := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 2; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 1 / 4 + (600 * S_geom) * Real.sqrt ε := by
          have h_le_s : ∑ k ∈ Finset.Icc 2 K_max, (k + 6 : ℝ) * ρ ^ k ≤ 2 * S_geom := by
            calc ∑ k ∈ Finset.Icc 2 K_max, (k + 6 : ℝ) * ρ ^ k
                ≤ ∑ k ∈ Finset.Icc 2 K_max, 2 * ((k + 4 : ℝ) * ρ ^ k) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                  nlinarith [pow_nonneg hρ_pos.le k]
              _ = 2 * ∑ k ∈ Finset.Icc 2 K_max, (k + 4 : ℝ) * ρ ^ k := by rw [← Finset.mul_sum]
              _ ≤ 2 * S_geom := by
                  gcongr
                  exact h_summable.sum_le_tsum (Finset.Icc 2 K_max) (fun k _ => by positivity)
          have h_sqrt_nonneg : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
          nlinarith [h_geom_half, h_le_s]
      _ = 1 / 4 + C_s * Real.sqrt ε := rfl
  have h_sqrt_eps : Real.sqrt ε = 1 / (2 * C_s) := by
    dsimp only [ε]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) * C_s ^ 2 = (2 * C_s) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [h_sqrt_eps] at h_final
  have h_half : C_s * (1 / (2 * C_s)) = 1 / 2 := by
    field_simp
  linarith

end PostMillenniumProblems.Analysis
