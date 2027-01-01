import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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

/-! ### Step 4: $L^2$ expansion of a finite sum of tube indicators -/

lemma integral_sq_sum_indicators {ι : Type*} [Fintype ι] (T : ι → Set (Fin 2 → ℝ))
    (hT : ∀ i, MeasurableSet (T i)) (hT_fin : ∀ i, volume (T i) ≠ ⊤) :
    ∫ y, (∑ i : ι, (T i).indicator (fun _ => (1 : ℝ)) y) ^ 2 =
      ∑ i : ι, ∑ j : ι, (volume (T i ∩ T j)).toReal := by
  have h_sq : ∀ y : Fin 2 → ℝ,
      (∑ i : ι, (T i).indicator (fun _ => (1 : ℝ)) y) ^ 2 =
        ∑ i : ι, ∑ j : ι, (T i ∩ T j).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : y ∈ T i <;> by_cases hj : y ∈ T j <;> simp [hi, hj]
  simp_rw [h_sq]
  have h_int : ∀ i j : ι,
      Integrable (fun y => (T i ∩ T j).indicator (fun _ => (1 : ℝ)) y) volume := by
    intro i j
    refine (integrable_indicator_iff ((hT i).inter (hT j))).mpr ?_
    exact integrableOn_const (hs := ne_top_of_le_ne_top (hT_fin i) (measure_mono Set.inter_subset_left))
  have h_sum_int : ∀ (s : Finset ι) (f : ι → (Fin 2 → ℝ) → ℝ),
      (∀ i ∈ s, Integrable (f i) volume) →
      Integrable (fun y => ∑ i ∈ s, f i y) volume ∧
      ∫ y, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y, f i y := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_int := hf a (Finset.mem_insert_self a s)
      have hs_int := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact ha_int.add hs_int.1
      · simp only [Finset.sum_insert ha]
        rw [integral_add ha_int hs_int.1, hs_int.2]
  rw [(h_sum_int Finset.univ _ fun i _ =>
      (h_sum_int Finset.univ _ fun j _ => h_int i j).1).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h_sum_int Finset.univ _ fun j _ => h_int i j).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ ((hT i).inter (hT j)), smul_eq_mul, mul_one]
  rfl

/-! ### Step 6: Analytic $L^2$ tube bound from angular-sum hypothesis -/

lemma l2_tube_bound_of_hypotheses {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (v x : ι → Fin 2 → ℝ) (hv : ∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1)
    (hdet : ∀ i j, i ≠ j → det2 (v i) (v j) ≠ 0)
    (h_ang : ∀ i, ∑ j ∈ Finset.univ.erase i, (|det2 (v i) (v j)|)⁻¹ ≤
      (8 / δ) * Real.log (8 * Real.pi / δ)) :
    let T := fun i => Metric.thickening δ (seg (x i) (v i))
    ∫ y, (∑ i : ι, (T i).indicator (fun _ => (1 : ℝ)) y) ^ 2 ≤
      (1 + 36 * Real.log (8 * Real.pi / δ)) * ∑ i : ι, (volume (T i)).toReal := by
  intro T
  have hT_meas : ∀ i, MeasurableSet (T i) := fun i => Metric.isOpen_thickening.measurableSet
  have hT_le : ∀ i, volume (T i) ≤ ENNReal.ofReal (6 * δ) :=
    fun i => volume_thickening_seg_le (x i) (v i) (hv i) δ hδ0 hδ1
  have hT_fin : ∀ i, volume (T i) ≠ ⊤ :=
    fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hT_le i)
  rw [integral_sq_sum_indicators T hT_meas hT_fin]
  have h_slab : ∀ i, T i ⊆
      {y : Fin 2 → ℝ | |dot2 y (rot90 (v i)) - dot2 (x i) (rot90 (v i))| ≤ 3 / 2 * δ} := by
    intro i y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨p, ⟨t, _, _, rfl⟩, hdist⟩
    rw [dist_pi_lt_iff hδ0] at hdist
    have h0 : |y 0 - (x i + t • v i) 0| < δ := by simpa [Real.dist_eq] using hdist 0
    have h1 : |y 1 - (x i + t • v i) 1| < δ := by simpa [Real.dist_eq] using hdist 1
    have h_l1 : |rot90 (v i) 0| + |rot90 (v i) 1| ≤ 3 / 2 := by
      have hsq : (|v i 0| + |v i 1|) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        nlinarith [hv i, sq_abs (v i 0), sq_abs (v i 1), sq_nonneg (|v i 0| - |v i 1|)]
      have hsum : |v i 0| + |v i 1| ≤ 3 / 2 := by
        nlinarith [abs_nonneg (v i 0), abs_nonneg (v i 1)]
      simpa [rot90, add_comm] using hsum
    have h_id : dot2 y (rot90 (v i)) - dot2 (x i) (rot90 (v i)) =
        dot2 (y - (x i + t • v i)) (rot90 (v i)) := by
      simp [dot2, rot90]; ring
    change |dot2 y (rot90 (v i)) - dot2 (x i) (rot90 (v i))| ≤ 3 / 2 * δ
    rw [h_id]
    calc |dot2 (y - (x i + t • v i)) (rot90 (v i))|
        ≤ |y 0 - (x i + t • v i) 0| * |rot90 (v i) 0| +
          |y 1 - (x i + t • v i) 1| * |rot90 (v i) 1| := by
          simp only [dot2, Pi.sub_apply]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ δ * |rot90 (v i) 0| + δ * |rot90 (v i) 1| := by gcongr
      _ = δ * (|rot90 (v i) 0| + |rot90 (v i) 1|) := by ring
      _ ≤ δ * (3 / 2) := by gcongr
      _ = 3 / 2 * δ := by ring
  have h_inter : ∀ i j, i ≠ j →
      (volume (T i ∩ T j)).toReal ≤ 9 * δ ^ 2 * (|det2 (v i) (v j)|)⁻¹ := by
    intro i j hij
    have hdet_rot : det2 (rot90 (v i)) (rot90 (v j)) = det2 (v i) (v j) := by
      simp [det2, rot90]; ring
    have hsub : T i ∩ T j ⊆
        {y : Fin 2 → ℝ | |dot2 y (rot90 (v i)) - dot2 (x i) (rot90 (v i))| ≤ 3 / 2 * δ ∧
          |dot2 y (rot90 (v j)) - dot2 (x j) (rot90 (v j))| ≤ 3 / 2 * δ} :=
      fun y ⟨hyi, hyj⟩ => ⟨h_slab i hyi, h_slab j hyj⟩
    have hvol : volume (T i ∩ T j) ≤ ENNReal.ofReal (9 * δ ^ 2 * (|det2 (v i) (v j)|)⁻¹) := by
      calc volume (T i ∩ T j)
          ≤ volume {y : Fin 2 → ℝ |
              |dot2 y (rot90 (v i)) - dot2 (x i) (rot90 (v i))| ≤ 3 / 2 * δ ∧
              |dot2 y (rot90 (v j)) - dot2 (x j) (rot90 (v j))| ≤ 3 / 2 * δ} :=
            measure_mono hsub
        _ = ENNReal.ofReal (4 * (3 / 2 * δ) * (3 / 2 * δ) / |det2 (rot90 (v i)) (rot90 (v j))|) :=
            volume_two_slab_Icc_eq (rot90 (v i)) (rot90 (v j)) (by rw [hdet_rot]; exact hdet i j hij)
              (dot2 (x i) (rot90 (v i))) (dot2 (x j) (rot90 (v j)))
              (3 / 2 * δ) (3 / 2 * δ) (by linarith) (by linarith)
        _ = ENNReal.ofReal (9 * δ ^ 2 * (|det2 (v i) (v j)|)⁻¹) := by
            rw [hdet_rot, div_eq_mul_inv]; congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have h_split : ∀ i : ι,
      (∑ j : ι, (volume (T i ∩ T j)).toReal) ≤
        (volume (T i)).toReal +
          9 * δ ^ 2 * ((8 / δ) * Real.log (8 * Real.pi / δ)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Set.inter_self]
    gcongr
    calc ∑ j ∈ Finset.univ.erase i, (volume (T i ∩ T j)).toReal
        ≤ ∑ j ∈ Finset.univ.erase i, 9 * δ ^ 2 * (|det2 (v i) (v j)|)⁻¹ :=
          Finset.sum_le_sum fun j hj => h_inter i j (Finset.ne_of_mem_erase hj).symm
      _ = 9 * δ ^ 2 * ∑ j ∈ Finset.univ.erase i, (|det2 (v i) (v j)|)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ 9 * δ ^ 2 * ((8 / δ) * Real.log (8 * Real.pi / δ)) := by
          gcongr
          exact h_ang i
  have h_sum_ge : 2 * δ * (Fintype.card ι : ℝ) ≤ ∑ i : ι, (volume (T i)).toReal := by
    have h_each : ∀ i : ι, 2 * δ ≤ (volume (T i)).toReal := by
      intro i
      exact (ENNReal.ofReal_le_iff_le_toReal (hT_fin i)).mp
        (volume_thickening_seg_ge (x i) (v i) (hv i) δ hδ0)
    calc 2 * δ * (Fintype.card ι : ℝ)
        = ∑ _i : ι, (2 * δ) := by simp [mul_comm]
      _ ≤ ∑ i : ι, (volume (T i)).toReal := Finset.sum_le_sum fun i _ => h_each i
  calc ∑ i : ι, ∑ j : ι, (volume (T i ∩ T j)).toReal
      ≤ ∑ i : ι, ((volume (T i)).toReal +
          9 * δ ^ 2 * ((8 / δ) * Real.log (8 * Real.pi / δ))) :=
        Finset.sum_le_sum fun i _ => h_split i
    _ = (∑ i : ι, (volume (T i)).toReal) +
          (Fintype.card ι : ℝ) * (9 * δ ^ 2 * ((8 / δ) * Real.log (8 * Real.pi / δ))) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ i : ι, (volume (T i)).toReal) +
          (36 * Real.log (8 * Real.pi / δ)) * (2 * δ * (Fintype.card ι : ℝ)) := by
        field_simp; ring
    _ ≤ (∑ i : ι, (volume (T i)).toReal) +
          (36 * Real.log (8 * Real.pi / δ)) * ∑ i : ι, (volume (T i)).toReal := by
        gcongr
        have h_log_pos : 0 ≤ Real.log (8 * Real.pi / δ) := by
          apply Real.log_nonneg
          rw [one_le_div hδ0]
          linarith [Real.two_le_pi]
        positivity
    _ = (1 + 36 * Real.log (8 * Real.pi / δ)) * ∑ i : ι, (volume (T i)).toReal := by ring

end PostMillenniumProblems.Analysis
