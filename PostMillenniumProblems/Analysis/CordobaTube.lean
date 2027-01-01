import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening
import PostMillenniumProblems.Analysis.Kakeya

/-!
# Córdoba's Planar $L^2$ Tube Estimate (Single-Tube Volume Probe)

Proves the two single-tube volume estimates for planar Kakeya tubes in `Fin 2 → ℝ`:
1. `volume_two_slab_eq`: the intersection of two slabs of width `2 * δ` in linearly
   independent directions `n, n'` has Lebesgue measure `4 * δ ^ 2 / |det2 n n'|`.
2. `volume_thickening_seg_ge` and `volume_thickening_seg_le`: for a unit direction `v`
   and `0 < δ < 1`, the `δ`-thickening of `seg x v` has measure in `[2 * δ, 6 * δ]`.
-/

namespace PostMillenniumProblems.Analysis

open MeasureTheory

/-- The unit segment from `x` in direction `v`: `{x + t • v | 0 ≤ t ≤ 1}`. -/
def seg (x v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = x + t • v}

/-- Two-dimensional determinant of `u, v : Fin 2 → ℝ`. -/
def det2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Quarter-turn rotation of `v : Fin 2 → ℝ`. -/
def rot90 (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-v 1, v 0]

/-- Euclidean dot product on `Fin 2 → ℝ`. -/
def dot2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1

lemma volume_two_slab_eq (n n' : Fin 2 → ℝ) (hdet : det2 n n' ≠ 0) (a b δ : ℝ) (hδ : 0 < δ) :
    volume {y : Fin 2 → ℝ | |dot2 y n - a| ≤ δ ∧ |dot2 y n' - b| ≤ δ} =
      ENNReal.ofReal (4 * δ ^ 2 / |det2 n n'|) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y => ![dot2 y n, dot2 y n']
      map_add' := fun y z => by
        ext i; fin_cases i <;> simp [dot2] <;> ring
      map_smul' := fun c y => by
        ext i; fin_cases i <;> simp [dot2] <;> ring }
  have hL_det : LinearMap.det L = det2 n n' := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) L, Matrix.det_fin_two]
    simp [L, dot2, det2]
  have hL_det_ne : LinearMap.det L ≠ 0 := by
    rw [hL_det]; exact hdet
  let S : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ (Fin.cons (Set.Icc (a - δ) (a + δ)) (Fin.cons (Set.Icc (b - δ) (b + δ)) finZeroElim))
  have hpre : {y : Fin 2 → ℝ | |dot2 y n - a| ≤ δ ∧ |dot2 y n' - b| ≤ δ} = L ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, S, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Fin.cons_zero, Fin.cons_one, Set.mem_Icc, L, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, abs_sub_le_iff]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hpre]
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hL_det_ne
  have h_pre_eq : volume (L ⁻¹' S) = (Measure.map L volume) S := by
    rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional L).measurable
      (MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Icc))]
  rw [h_pre_eq, hmap, smul_apply, smul_eq_mul, hL_det]
  have hS : volume S = ENNReal.ofReal (4 * δ ^ 2) := by
    rw [volume_pi_pi]
    simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [hS, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_inv]
  ring

lemma volume_two_slab_Ioo_eq (n n' : Fin 2 → ℝ) (hdet : det2 n n' ≠ 0) (a b r1 r2 : ℝ)
    (hr1 : 0 < r1) (_hr2 : 0 < r2) :
    volume {y : Fin 2 → ℝ | |dot2 y n - a| < r1 ∧ |dot2 y n' - b| < r2} =
      ENNReal.ofReal (4 * r1 * r2 / |det2 n n'|) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y => ![dot2 y n, dot2 y n']
      map_add' := fun y z => by ext i; fin_cases i <;> simp [dot2] <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp [dot2] <;> ring }
  have hL_det : LinearMap.det L = det2 n n' := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) L, Matrix.det_fin_two]
    simp [L, dot2, det2]
  have hL_det_ne : LinearMap.det L ≠ 0 := by rw [hL_det]; exact hdet
  let S : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ (Fin.cons (Set.Ioo (a - r1) (a + r1)) (Fin.cons (Set.Ioo (b - r2) (b + r2)) finZeroElim))
  have hpre : {y : Fin 2 → ℝ | |dot2 y n - a| < r1 ∧ |dot2 y n' - b| < r2} = L ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, S, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Fin.cons_zero, Fin.cons_one, Set.mem_Ioo, L, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, abs_sub_lt_iff]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hpre]
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hL_det_ne
  have h_pre_eq : volume (L ⁻¹' S) = (Measure.map L volume) S := by
    rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional L).measurable
      (MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Ioo))]
  rw [h_pre_eq, hmap, smul_apply, smul_eq_mul, hL_det]
  have hS : volume S = ENNReal.ofReal (4 * r1 * r2) := by
    rw [volume_pi_pi]
    simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [hS, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_inv]
  ring

lemma volume_thickening_seg_ge (x v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal (2 * δ) ≤ volume (Metric.thickening δ (seg x v)) := by
  let R : Set (Fin 2 → ℝ) :=
    {y | |dot2 (y - x) v - 1 / 2| < 1 / 2 ∧ |dot2 (y - x) (rot90 v) - 0| < δ}
  have hR_sub : R ⊆ Metric.thickening δ (seg x v) := by
    intro y hy
    rcases hy with ⟨ht, hs⟩
    rw [Metric.mem_thickening_iff]
    set t := dot2 (y - x) v
    set s := dot2 (y - x) (rot90 v)
    have ht0 : 0 < t := by linarith [abs_sub_lt_iff.mp ht]
    have ht1 : t < 1 := by linarith [abs_sub_lt_iff.mp ht]
    refine ⟨x + t • v, ⟨t, ht0.le, ht1.le, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hδ]
    have h_decomp : y - (x + t • v) = s • rot90 v := by
      ext i; fin_cases i
      · simp [t, s, dot2, rot90]; linear_combination -(y 0 - x 0) * hv
      · simp [t, s, dot2, rot90]; linear_combination -(y 1 - x 1) * hv
    have hs_abs : |s| < δ := by simpa using hs
    have hv0 : |v 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩
    have hv1 : |v 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0)], by nlinarith [sq_nonneg (v 0)]⟩
    intro i
    rw [Real.dist_eq]
    have hi : y i - (x + t • v) i = (s • rot90 v) i := congrFun h_decomp i
    rw [hi]
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, rot90, Fin.zero_eta, Matrix.cons_val_zero, abs_mul, abs_neg]
      nlinarith [abs_nonneg s, abs_nonneg (v 1)]
    · simp [rot90, abs_mul]
      nlinarith [abs_nonneg s, abs_nonneg (v 0)]
  have hR_vol : volume R = ENNReal.ofReal (2 * δ) := by
    have h_trans : R = (fun y => y + (-x)) ⁻¹'
        {y : Fin 2 → ℝ | |dot2 y v - 1 / 2| < 1 / 2 ∧ |dot2 y (rot90 v) - 0| < δ} := by
      ext y; simp [R, sub_eq_add_neg]
    rw [h_trans, measure_preimage_add_right]
    have hdet : det2 v (rot90 v) = 1 := by
      simp [det2, rot90]; linear_combination hv
    rw [volume_two_slab_Ioo_eq v (rot90 v) (by rw [hdet]; exact one_ne_zero) (1 / 2) 0 (1 / 2) δ
      (by norm_num) hδ, hdet, abs_one, div_one]
    congr 1; ring
  rw [← hR_vol]
  exact measure_mono hR_sub

lemma volume_two_slab_Icc_eq (n n' : Fin 2 → ℝ) (hdet : det2 n n' ≠ 0) (a b r1 r2 : ℝ)
    (hr1 : 0 < r1) (_hr2 : 0 < r2) :
    volume {y : Fin 2 → ℝ | |dot2 y n - a| ≤ r1 ∧ |dot2 y n' - b| ≤ r2} =
      ENNReal.ofReal (4 * r1 * r2 / |det2 n n'|) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y => ![dot2 y n, dot2 y n']
      map_add' := fun y z => by ext i; fin_cases i <;> simp [dot2] <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp [dot2] <;> ring }
  have hL_det : LinearMap.det L = det2 n n' := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) L, Matrix.det_fin_two]
    simp [L, dot2, det2]
  have hL_det_ne : LinearMap.det L ≠ 0 := by rw [hL_det]; exact hdet
  let S : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ (Fin.cons (Set.Icc (a - r1) (a + r1)) (Fin.cons (Set.Icc (b - r2) (b + r2)) finZeroElim))
  have hpre : {y : Fin 2 → ℝ | |dot2 y n - a| ≤ r1 ∧ |dot2 y n' - b| ≤ r2} = L ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, S, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Fin.cons_zero, Fin.cons_one, Set.mem_Icc, L, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, abs_sub_le_iff]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hpre]
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hL_det_ne
  have h_pre_eq : volume (L ⁻¹' S) = (Measure.map L volume) S := by
    rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional L).measurable
      (MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Icc))]
  rw [h_pre_eq, hmap, smul_apply, smul_eq_mul, hL_det]
  have hS : volume S = ENNReal.ofReal (4 * r1 * r2) := by
    rw [volume_pi_pi]
    simp only [Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [hS, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_inv]
  ring

lemma volume_thickening_seg_le (x v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    volume (Metric.thickening δ (seg x v)) ≤ ENNReal.ofReal (6 * δ) := by
  let R : Set (Fin 2 → ℝ) :=
    {y | |dot2 (y - x) v - 1 / 2| ≤ 1 / 2 + 3 / 2 * δ ∧
         |dot2 (y - x) (rot90 v) - 0| ≤ 3 / 2 * δ}
  have hsub : Metric.thickening δ (seg x v) ⊆ R := by
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨p, ⟨t, ht0, ht1, rfl⟩, hdist⟩
    rw [dist_pi_lt_iff hδ0] at hdist
    have h0 : |y 0 - (x + t • v) 0| < δ := by simpa [Real.dist_eq] using hdist 0
    have h1 : |y 1 - (x + t • v) 1| < δ := by simpa [Real.dist_eq] using hdist 1
    have h_l1_v : |v 0| + |v 1| ≤ 3 / 2 := by
      have hsq : (|v 0| + |v 1|) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_abs (v 0), sq_abs (v 1), sq_nonneg (|v 0| - |v 1|)]
      nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
    have hdot : ∀ n : Fin 2 → ℝ, |n 0| + |n 1| ≤ 3 / 2 →
        |dot2 (y - (x + t • v)) n| ≤ 3 / 2 * δ := by
      intro n hn
      calc |dot2 (y - (x + t • v)) n|
          = |(y 0 - (x + t • v) 0) * n 0 + (y 1 - (x + t • v) 1) * n 1| := by
            simp [dot2]
        _ ≤ |(y 0 - (x + t • v) 0) * n 0| + |(y 1 - (x + t • v) 1) * n 1| := abs_add_le _ _
        _ = |y 0 - (x + t • v) 0| * |n 0| + |y 1 - (x + t • v) 1| * |n 1| := by
            rw [abs_mul, abs_mul]
        _ ≤ δ * |n 0| + δ * |n 1| := by
            gcongr
        _ = δ * (|n 0| + |n 1|) := by ring
        _ ≤ δ * (3 / 2) := by gcongr
        _ = 3 / 2 * δ := by ring
    have hv_dot : |dot2 (y - (x + t • v)) v| ≤ 3 / 2 * δ := hdot v h_l1_v
    have hrot_dot : |dot2 (y - (x + t • v)) (rot90 v)| ≤ 3 / 2 * δ := by
      apply hdot (rot90 v)
      simpa [rot90, add_comm] using h_l1_v
    have h_v_id : dot2 (y - x) v = t + dot2 (y - (x + t • v)) v := by
      simp [dot2]; linear_combination t * hv
    have h_rot_id : dot2 (y - x) (rot90 v) = dot2 (y - (x + t • v)) (rot90 v) := by
      simp [dot2, rot90]; ring
    refine ⟨?_, ?_⟩
    · rw [h_v_id]
      calc |t + dot2 (y - (x + t • v)) v - 1 / 2|
          = |(t - 1 / 2) + dot2 (y - (x + t • v)) v| := by ring_nf
        _ ≤ |t - 1 / 2| + |dot2 (y - (x + t • v)) v| := abs_add_le _ _
        _ ≤ 1 / 2 + 3 / 2 * δ := by
            gcongr
            rw [abs_le]; constructor <;> linarith
    · rw [h_rot_id, sub_zero]
      exact hrot_dot
  have hR_vol : volume R = ENNReal.ofReal ((1 + 3 * δ) * (3 * δ)) := by
    have h_trans : R = (fun y => y + (-x)) ⁻¹'
        {y : Fin 2 → ℝ | |dot2 y v - 1 / 2| ≤ 1 / 2 + 3 / 2 * δ ∧
          |dot2 y (rot90 v) - 0| ≤ 3 / 2 * δ} := by
      ext y; simp [R, sub_eq_add_neg]
    rw [h_trans, measure_preimage_add_right]
    have hdet : det2 v (rot90 v) = 1 := by
      simp [det2, rot90]; linear_combination hv
    rw [volume_two_slab_Icc_eq v (rot90 v) (by rw [hdet]; exact one_ne_zero)
      (1 / 2) 0 (1 / 2 + 3 / 2 * δ) (3 / 2 * δ) (by linarith) (by linarith),
      hdet, abs_one, div_one]
    congr 1; ring
  calc volume (Metric.thickening δ (seg x v))
      ≤ volume R := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 3 * δ) * (3 * δ)) := hR_vol
    _ ≤ ENNReal.ofReal (6 * δ) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith

end PostMillenniumProblems.Analysis
