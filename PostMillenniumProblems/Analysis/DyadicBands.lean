import PostMillenniumProblems.Analysis.CordobaTube
import PostMillenniumProblems.Analysis.HausdorffCover

/-!
# Dyadic Bands for Planar Kakeya Sets

Partitions a finite ball cover `{B(c_i, r_i)}_{i ∈ Fin M}` (`0 < r_i < 1/4`) into
dyadic bands `2^{-(k+1)} ≤ r_i < 2^{-k}` (`k ≥ 2`), and establishes measurability,
volume bounds, and 1D segment coverage across bands.
-/

namespace PostMillenniumProblems.Analysis

open MeasureTheory
open scoped ENNReal

/-- Indices of balls in a finite cover whose radii lie in `[2^{-(k+1)}, 2^{-k})`. -/
noncomputable def dyadicBand {M : ℕ} (r : Fin M → ℝ) (k : ℕ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter (fun i => (1 / 2 : ℝ) ^ (k + 1) ≤ r i ∧ r i < (1 / 2 : ℝ) ^ k)

/-- Union of balls in dyadic band `k` (with dilation factor `α`). -/
def bandUnion {M : ℕ} (α : ℝ) (c : Fin M → Fin 2 → ℝ) (r : Fin M → ℝ) (k : ℕ) :
    Set (Fin 2 → ℝ) :=
  ⋃ i ∈ dyadicBand r k, Metric.ball (c i) (α * r i)

lemma bandUnion_measurable {M : ℕ} (α : ℝ) (c : Fin M → Fin 2 → ℝ) (r : Fin M → ℝ) (k : ℕ) :
    MeasurableSet (bandUnion α c r k) :=
  MeasurableSet.biUnion (dyadicBand r k).countable_toSet fun _ _ => Metric.isOpen_ball.measurableSet

lemma exists_dyadicBand_mem {M : ℕ} (r : Fin M → ℝ) (i : Fin M)
    (hr0 : 0 < r i) (hr1 : r i < 1 / 4) :
    ∃ k : ℕ, 2 ≤ k ∧ i ∈ dyadicBand r k := by
  have h_ex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ r i := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  let k := Nat.find h_ex - 1
  have hk_spec : (1 / 2 : ℝ) ^ (Nat.find h_ex) ≤ r i := Nat.find_spec h_ex
  have hn_ge3 : 3 ≤ Nat.find h_ex := by
    by_contra hlt
    push Not at hlt
    have hle : Nat.find h_ex ≤ 2 := by omega
    have hpow : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (Nat.find h_ex) := by
      have : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [this]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith
  refine ⟨k, by omega, ?_⟩
  rw [dyadicBand, Finset.mem_filter]
  refine ⟨Finset.mem_univ i, ?_, ?_⟩
  · have : k + 1 = Nat.find h_ex := by omega
    rw [this]; exact hk_spec
  · have hlt : k < Nat.find h_ex := by omega
    have hnot := Nat.find_min h_ex hlt
    push Not at hnot
    exact hnot

lemma volume_ball_fin2_le (c : Fin 2 → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball c R) ≤ ENNReal.ofReal (4 * R ^ 2) := by
  have hsub : Metric.ball c R ⊆
      Set.pi Set.univ (Fin.cons (Set.Icc (c 0 - R) (c 0 + R))
        (Fin.cons (Set.Icc (c 1 - R) (c 1 + R)) finZeroElim)) := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have hy' := (dist_pi_lt_iff (lt_of_le_of_lt dist_nonneg hy)).mp hy
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two,
      Fin.cons_zero, Fin.cons_one, Set.mem_Icc]
    have h0 : |y 0 - c 0| ≤ R := (by simpa [Real.dist_eq] using hy' 0 : |y 0 - c 0| < R).le
    have h1 : |y 1 - c 1| ≤ R := (by simpa [Real.dist_eq] using hy' 1 : |y 1 - c 1| < R).le
    exact ⟨⟨by linarith [abs_le.mp h0], by linarith [abs_le.mp h0]⟩,
           ⟨by linarith [abs_le.mp h1], by linarith [abs_le.mp h1]⟩⟩
  calc volume (Metric.ball c R)
      ≤ volume (Set.pi Set.univ (Fin.cons (Set.Icc (c 0 - R) (c 0 + R))
          (Fin.cons (Set.Icc (c 1 - R) (c 1 + R)) finZeroElim))) := measure_mono hsub
    _ = ENNReal.ofReal (4 * R ^ 2) := by
        rw [volume_pi_pi, Fin.prod_univ_two]
        simp only [Fin.cons_zero, Fin.cons_one, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

lemma volume_bandUnion_le {M : ℕ} (α : ℝ) (hα : 0 ≤ α) (c : Fin M → Fin 2 → ℝ)
    (r : Fin M → ℝ) (hr : ∀ i, 0 ≤ r i) (k : ℕ) :
    volume (bandUnion α c r k) ≤
      ENNReal.ofReal (∑ i ∈ dyadicBand r k, 4 * (α * r i) ^ 2) := by
  calc volume (bandUnion α c r k)
      ≤ ∑ i ∈ dyadicBand r k, volume (Metric.ball (c i) (α * r i)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ dyadicBand r k, ENNReal.ofReal (4 * (α * r i) ^ 2) :=
        Finset.sum_le_sum fun i _ => volume_ball_fin2_le (c i) (mul_nonneg hα (hr i))
    _ = ENNReal.ofReal (∑ i ∈ dyadicBand r k, 4 * (α * r i) ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity).symm

/-! ### 1D segment coverage via parameter Lebesgue measure on `[0, 1]` -/

/-- Parameter set in `[0, 1]` where the segment `t ↦ x + t • v` meets `E`. -/
def segParam (x v : Fin 2 → ℝ) (E : Set (Fin 2 → ℝ)) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) 1 | x + t • v ∈ E}

lemma segParam_measurable (x v : Fin 2 → ℝ) {E : Set (Fin 2 → ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (segParam x v E) := by
  have h_cont : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact measurableSet_Icc.inter (hE.preimage h_cont.measurable)

lemma segParam_volume_le_one (x v : Fin 2 → ℝ) (E : Set (Fin 2 → ℝ)) :
    volume (segParam x v E) ≤ 1 := by
  calc volume (segParam x v E)
      ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono (fun _ ht => ht.1)
    _ = 1 := by simp [Real.volume_Icc]

lemma segParam_sum_ge_one (x v : Fin 2 → ℝ) (S : Finset ℕ) (E : ℕ → Set (Fin 2 → ℝ))
    (hcov : seg x v ⊆ ⋃ k ∈ S, E k) :
    1 ≤ ∑ k ∈ S, (volume (segParam x v (E k))).toReal := by
  have h_icc_sub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ k ∈ S, segParam x v (E k) := by
    intro t ht
    have hmem : x + t • v ∈ seg x v := ⟨t, ht.1, ht.2, rfl⟩
    obtain ⟨k, hkS, hkE⟩ := Set.mem_iUnion₂.mp (hcov hmem)
    exact Set.mem_iUnion₂.mpr ⟨k, hkS, ht, hkE⟩
  have h_vol : (1 : ℝ≥0∞) ≤ ∑ k ∈ S, volume (segParam x v (E k)) := by
    calc (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
      _ ≤ volume (⋃ k ∈ S, segParam x v (E k)) := measure_mono h_icc_sub
      _ ≤ ∑ k ∈ S, volume (segParam x v (E k)) := measure_biUnion_finset_le _ _
  have h_fin : ∀ k ∈ S, volume (segParam x v (E k)) ≠ ⊤ := fun k _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (segParam_volume_le_one x v (E k))
  have h_eq : ∑ k ∈ S, ENNReal.ofReal (volume (segParam x v (E k))).toReal =
      ∑ k ∈ S, volume (segParam x v (E k)) :=
    Finset.sum_congr rfl fun k hk => ENNReal.ofReal_toReal (h_fin k hk)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).mp
    (by rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      h_eq]; exact h_vol)

lemma exists_band_high_seg_coverage (x v : Fin 2 → ℝ) (S : Finset ℕ) (E : ℕ → Set (Fin 2 → ℝ))
    (hcov : seg x v ⊆ ⋃ k ∈ S, E k) (w : ℕ → ℝ) (hw : ∑ k ∈ S, w k < 1) :
    ∃ k ∈ S, w k ≤ (volume (segParam x v (E k))).toReal := by
  by_contra h_all
  push Not at h_all
  have h_sum_lt : ∑ k ∈ S, (volume (segParam x v (E k))).toReal < ∑ k ∈ S, w k := by
    by_cases hS : S.Nonempty
    · exact Finset.sum_lt_sum (fun k hk => (h_all k hk).le)
        (let ⟨k, hk⟩ := hS; ⟨k, hk, h_all k hk⟩)
    · have hS_eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hS_eq
      have h1 := segParam_sum_ge_one x v ∅ E hcov
      simp at h1
      linarith
  linarith [segParam_sum_ge_one x v S E hcov]

/-! ### 1D-to-2D tube intersection lower bound -/

lemma volume_bandUnion_inter_tube_ge {M : ℕ} (c : Fin M → Fin 2 → ℝ) (r : Fin M → ℝ)
    (k : ℕ) (x v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    let δ := (1 / 2 : ℝ) ^ (k + 1)
    ENNReal.ofReal (δ * (volume (segParam x v (bandUnion 1 c r k))).toReal) ≤
      volume (bandUnion 2 c r k ∩ tube δ x v) := by
  intro δ
  have hδ : 0 < δ := by positivity
  let A : Set ℝ := segParam x v (bandUnion 1 c r k)
  let P : Set (Fin 2 → ℝ) := Set.pi Set.univ (Fin.cons A (Fin.cons (Set.Ioo (-δ / 2) (δ / 2)) finZeroElim))
  let L_inv : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y => ![dot2 y v, dot2 y (rot90 v)]
      map_add' := fun y z => by ext i; fin_cases i <;> simp [dot2] <;> ring
      map_smul' := fun a y => by ext i; fin_cases i <;> simp [dot2] <;> ring }
  have hL_det : LinearMap.det L_inv = 1 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) L_inv, Matrix.det_fin_two]
    simp [L_inv, dot2, rot90]; linear_combination hv
  have hL_det_ne : LinearMap.det L_inv ≠ 0 := by rw [hL_det]; exact one_ne_zero
  let Q : Set (Fin 2 → ℝ) := (fun y => y + (-x)) ⁻¹' (L_inv ⁻¹' P)
  have hQ_sub : Q ⊆ bandUnion 2 c r k ∩ tube δ x v := by
    intro y hy
    simp only [Q, Set.mem_preimage, P, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Fin.cons_zero, Fin.cons_one, Set.mem_Ioo, L_inv, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_eq_add_neg] at hy
    rcases hy with ⟨⟨⟨ht0, ht1⟩, hband⟩, hp1⟩
    set t := dot2 (y - x) v
    set s := dot2 (y - x) (rot90 v)
    rw [bandUnion, Set.mem_iUnion₂] at hband
    rcases hband with ⟨i, hi, hball⟩
    have hri_ge : δ ≤ r i := (Finset.mem_filter.mp hi).2.1
    have h_dist_p : dist y (x + t • v) < δ / 2 := by
      rw [dist_pi_lt_iff (by linarith : 0 < δ / 2)]
      have h_decomp : y - (x + t • v) = s • rot90 v := by
        ext j; fin_cases j
        · simp [t, s, dot2, rot90]; linear_combination -(y 0 - x 0) * hv
        · simp [t, s, dot2, rot90]; linear_combination -(y 1 - x 1) * hv
      have hv0 : |v 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩
      have hv1 : |v 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0)], by nlinarith [sq_nonneg (v 0)]⟩
      have hs_abs : |s| < δ / 2 := abs_lt.mpr ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
      intro j
      rw [Real.dist_eq]
      have hj : y j - (x + t • v) j = (s • rot90 v) j := congrFun h_decomp j
      rw [hj]
      fin_cases j
      · simp only [Pi.smul_apply, smul_eq_mul, rot90, Fin.zero_eta, Matrix.cons_val_zero,
          abs_mul, abs_neg]
        nlinarith [abs_nonneg s, abs_nonneg (v 1)]
      · simp [rot90, abs_mul]
        nlinarith [abs_nonneg s, abs_nonneg (v 0)]
    refine ⟨?_, ?_⟩
    · rw [bandUnion, Set.mem_iUnion₂]
      refine ⟨i, hi, ?_⟩
      rw [Metric.mem_ball] at hball ⊢
      calc dist y (c i)
          ≤ dist y (x + t • v) + dist (x + t • v) (c i) := dist_triangle _ _ _
        _ < δ / 2 + 1 * r i := add_lt_add h_dist_p hball
        _ ≤ 2 * r i := by linarith
    · rw [tube, tubeLen, Metric.mem_thickening_iff]
      exact ⟨x + t • v, ⟨t, ht0, ht1, rfl⟩, lt_trans h_dist_p (by linarith)⟩
  have hP_meas : MeasurableSet P :=
    MeasurableSet.univ_pi fun i => by
      fin_cases i
      · exact segParam_measurable x v (bandUnion_measurable 1 c r k)
      · exact measurableSet_Ioo
  have hP_vol : volume P = ENNReal.ofReal (δ * (volume A).toReal) := by
    rw [volume_pi_pi, Fin.prod_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one, Real.volume_Ioo]
    have hA_fin : volume A ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (segParam_volume_le_one x v _)
    rw [← ENNReal.ofReal_toReal hA_fin, mul_comm, ← ENNReal.ofReal_mul (by linarith [hδ])]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
  have hQ_vol : volume Q = volume P := by
    dsimp only [Q]
    rw [measure_preimage_add_right, ← Measure.map_apply (LinearMap.continuous_of_finiteDimensional L_inv).measurable hP_meas,
      Real.map_linearMap_volume_pi_eq_smul_volume_pi hL_det_ne, smul_apply, smul_eq_mul, hL_det,
      inv_one, abs_one, ENNReal.ofReal_one, one_mul]
  rw [← hP_vol, ← hQ_vol]
  exact measure_mono hQ_sub

end PostMillenniumProblems.Analysis
