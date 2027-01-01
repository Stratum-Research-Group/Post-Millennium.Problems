import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Harmonic.Bounds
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

/-! ### Step 3 & Step 5: Explicit direction grid and harmonic angular sum -/

/-- Unit vector at angle `θ`. -/
noncomputable def dirVec (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos θ, Real.sin θ]

lemma dirVec_unit (θ : ℝ) : dirVec θ 0 ^ 2 + dirVec θ 1 ^ 2 = 1 := by
  simp only [dirVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Real.cos_sq_add_sin_sq θ

lemma det2_dirVec (θ₁ θ₂ : ℝ) : det2 (dirVec θ₁) (dirVec θ₂) = Real.sin (θ₂ - θ₁) := by
  simp only [det2, dirVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_sub]
  ring

/-- Number of grid directions in `[0, π)` at spacing `δ / 2`. -/
noncomputable def gridN (δ : ℝ) : ℕ :=
  Nat.floor (2 * Real.pi / δ)

lemma gridN_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) : 0 < gridN δ := by
  rw [gridN, Nat.floor_pos]
  rw [le_div_iff₀ hδ0]
  linarith [Real.two_le_pi]

lemma gridN_ge {δ : ℝ} (_hδ0 : 0 < δ) : 2 * Real.pi / δ - 1 < (gridN δ : ℝ) :=
  Nat.sub_one_lt_floor _

lemma gridN_le {δ : ℝ} (hδ0 : 0 < δ) : (gridN δ : ℝ) ≤ 2 * Real.pi / δ :=
  Nat.floor_le (by positivity)

/-- Explicit grid of unit directions in `[0, π)` at angular spacing `δ / 2`. -/
noncomputable def gridDir (δ : ℝ) (i : Fin (gridN δ)) : Fin 2 → ℝ :=
  dirVec ((i : ℝ) * (δ / 2))

lemma gridDir_unit (δ : ℝ) (i : Fin (gridN δ)) :
    gridDir δ i 0 ^ 2 + gridDir δ i 1 ^ 2 = 1 :=
  dirVec_unit _

lemma gridDir_det_ge {δ : ℝ} (hδ0 : 0 < δ) (i j : Fin (gridN δ)) (hij : i ≠ j) :
    ((min ((i.1 : ℤ) - j.1).natAbs (gridN δ - ((i.1 : ℤ) - j.1).natAbs) : ℕ) : ℝ) * δ / Real.pi ≤
      |det2 (gridDir δ i) (gridDir δ j)| := by
  rw [gridDir, gridDir, det2_dirVec]
  set k : ℕ := ((i.1 : ℤ) - j.1).natAbs
  have hk_pos : 1 ≤ k := by
    rw [Nat.succ_le_iff, Int.natAbs_pos]
    intro h
    exact hij (Fin.ext (by omega))
  have hk_lt : k < gridN δ := by
    have hi : i.1 < gridN δ := i.2
    have hj : j.1 < gridN δ := j.2
    omega
  have h_sin_abs : |Real.sin ((j : ℝ) * (δ / 2) - (i : ℝ) * (δ / 2))| =
      Real.sin ((k : ℝ) * (δ / 2)) := by
    have hk_eq : (k : ℝ) * (δ / 2) = |((j : ℝ) - (i : ℝ)) * (δ / 2)| := by
      have hsub : ((j : ℝ) - (i : ℝ)) = -(((i.1 : ℤ) - j.1 : ℤ) : ℝ) := by push_cast; ring
      rw [abs_mul, abs_of_pos (by linarith : 0 < δ / 2), hsub, abs_neg,
        ← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    have h_le_pi : (k : ℝ) * (δ / 2) ≤ Real.pi := by
      have hN : (gridN δ : ℝ) ≤ 2 * Real.pi / δ := gridN_le hδ0
      have hk' : (k : ℝ) ≤ gridN δ := Nat.cast_le.mpr hk_lt.le
      calc (k : ℝ) * (δ / 2) ≤ (gridN δ : ℝ) * (δ / 2) := by gcongr
        _ ≤ (2 * Real.pi / δ) * (δ / 2) := by gcongr
        _ = Real.pi := by field_simp
    have h_nonneg : 0 ≤ Real.sin ((k : ℝ) * (δ / 2)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h_le_pi
    rcases le_total (i : ℝ) (j : ℝ) with hij' | hji'
    · have h_eq : (j : ℝ) * (δ / 2) - (i : ℝ) * (δ / 2) = (k : ℝ) * (δ / 2) := by
        rw [← sub_mul, hk_eq, abs_of_nonneg (by nlinarith)]
      rw [h_eq, abs_of_nonneg h_nonneg]
    · have h_eq : (j : ℝ) * (δ / 2) - (i : ℝ) * (δ / 2) = -((k : ℝ) * (δ / 2)) := by
        rw [← sub_mul, hk_eq, abs_of_nonpos (by nlinarith)]
        ring
      rw [h_eq, Real.sin_neg, abs_neg, abs_of_nonneg h_nonneg]
  rw [h_sin_abs]
  by_cases h_half : (k : ℝ) * (δ / 2) ≤ Real.pi / 2
  · have hsin := Real.mul_le_sin (by positivity) h_half
    have hmin : ((min k (gridN δ - k) : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (min_le_left k (gridN δ - k))
    calc ((min k (gridN δ - k) : ℕ) : ℝ) * δ / Real.pi
        ≤ (k : ℝ) * δ / Real.pi := by gcongr
      _ = 2 / Real.pi * ((k : ℝ) * (δ / 2)) := by ring
      _ ≤ Real.sin ((k : ℝ) * (δ / 2)) := hsin
  · push Not at h_half
    have hN : (gridN δ : ℝ) * (δ / 2) ≤ Real.pi := by
      have := gridN_le hδ0
      calc (gridN δ : ℝ) * (δ / 2) ≤ (2 * Real.pi / δ) * (δ / 2) := by gcongr
        _ = Real.pi := by field_simp
    have h_pi_sub : 0 ≤ Real.pi - (k : ℝ) * (δ / 2) := by
      have hk' : (k : ℝ) ≤ gridN δ := by exact_mod_cast hk_lt.le
      linarith [show (k : ℝ) * (δ / 2) ≤ (gridN δ : ℝ) * (δ / 2) by gcongr]
    have h_pi_half : Real.pi - (k : ℝ) * (δ / 2) ≤ Real.pi / 2 := by linarith
    have hsin := Real.mul_le_sin h_pi_sub h_pi_half
    rw [Real.sin_pi_sub] at hsin
    have hm_le : ((gridN δ - k : ℕ) : ℝ) * (δ / 2) ≤ Real.pi - (k : ℝ) * (δ / 2) := by
      rw [Nat.cast_sub hk_lt.le]
      linarith
    have hmin : ((min k (gridN δ - k) : ℕ) : ℝ) ≤ (gridN δ - k : ℕ) :=
      Nat.cast_le.mpr (min_le_right k (gridN δ - k))
    calc ((min k (gridN δ - k) : ℕ) : ℝ) * δ / Real.pi
        ≤ ((gridN δ - k : ℕ) : ℝ) * δ / Real.pi := by gcongr
      _ = 2 / Real.pi * (((gridN δ - k : ℕ) : ℝ) * (δ / 2)) := by ring
      _ ≤ 2 / Real.pi * (Real.pi - (k : ℝ) * (δ / 2)) := by gcongr
      _ ≤ Real.sin ((k : ℝ) * (δ / 2)) := hsin

lemma gridDir_det_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (i j : Fin (gridN δ)) (hij : i ≠ j) :
    det2 (gridDir δ i) (gridDir δ j) ≠ 0 := by
  have hge := gridDir_det_ge hδ0 i j hij
  set k := ((i.1 : ℤ) - j.1).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (fun h => hij (Fin.ext (by omega)))
  have hk_lt : k < gridN δ := by
    have hi : i.1 < gridN δ := i.2
    have hj : j.1 < gridN δ := j.2
    omega
  have hmin_pos : (0 : ℝ) < ((min k (gridN δ - k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min hk_pos (Nat.sub_pos_of_lt hk_lt))
  have hpi := Real.pi_pos
  have hpos : 0 < |det2 (gridDir δ i) (gridDir δ j)| :=
    lt_of_lt_of_le (by positivity) hge
  exact abs_pos.mp hpos

lemma gridDir_ang_sum {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (i : Fin (gridN δ)) :
    ∑ j ∈ Finset.univ.erase i, (|det2 (gridDir δ i) (gridDir δ j)|)⁻¹ ≤
      (32 / δ) * Real.log (8 * Real.pi / δ) := by
  let m : Fin (gridN δ) → ℕ := fun j =>
    min ((i.1 : ℤ) - j.1).natAbs (gridN δ - ((i.1 : ℤ) - j.1).natAbs)
  have hm_mem : ∀ j ∈ Finset.univ.erase i, m j ∈ Finset.Icc 1 (gridN δ) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hk_pos : 1 ≤ ((i.1 : ℤ) - j.1).natAbs := by
      rw [Nat.succ_le_iff, Int.natAbs_pos]
      intro h; exact hij (Fin.ext (by omega))
    have hk_lt : ((i.1 : ℤ) - j.1).natAbs < gridN δ := by
      have hi : i.1 < gridN δ := i.2
      have hj' : j.1 < gridN δ := j.2
      omega
    rw [Finset.mem_Icc]
    exact ⟨le_min hk_pos (Nat.sub_pos_of_lt hk_lt), le_trans (min_le_left _ _) hk_lt.le⟩
  have h_term : ∀ j ∈ Finset.univ.erase i,
      (|det2 (gridDir δ i) (gridDir δ j)|)⁻¹ ≤ Real.pi / δ * ((m j : ℝ)⁻¹) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hge := gridDir_det_ge hδ0 i j hij
    have hm_pos : (0 : ℝ) < (m j : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (hm_mem j hj)).1
    have hpi := Real.pi_pos
    calc (|det2 (gridDir δ i) (gridDir δ j)|)⁻¹
        ≤ (((m j : ℝ) * δ / Real.pi))⁻¹ :=
          inv_anti₀ (by positivity) hge
      _ = Real.pi / δ * (m j : ℝ)⁻¹ := by field_simp
  have h_fib : ∀ k ∈ Finset.Icc 1 (gridN δ),
      ((Finset.univ.erase i).filter (fun j => m j = k)).card ≤ 4 := by
    intro k hk
    let S : Finset ℕ := {i.1 + k, i.1 - k, i.1 + (gridN δ - k), i.1 - (gridN δ - k)}
    have h_maps : Set.MapsTo Fin.val
        ((Finset.univ.erase i).filter (fun j => m j = k) : Set (Fin (gridN δ))) (S : Set ℕ) := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      have hmj : m j = k := hj.2
      have hcases : ((i.1 : ℤ) - j.1).natAbs = k ∨
          gridN δ - ((i.1 : ℤ) - j.1).natAbs = k := by
        dsimp only [m] at hmj
        rcases min_cases ((i.1 : ℤ) - j.1).natAbs (gridN δ - ((i.1 : ℤ) - j.1).natAbs) with
          ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> linarith
      have hj_val : j.1 = i.1 + k ∨ j.1 = i.1 - k ∨
          j.1 = i.1 + (gridN δ - k) ∨ j.1 = i.1 - (gridN δ - k) := by
        rcases hcases with h | h <;> omega
      rw [Finset.mem_coe]
      rcases hj_val with h | h | h | h <;> simp [S, h]
    have h_inj : Set.InjOn Fin.val
        ((Finset.univ.erase i).filter (fun j => m j = k) : Set (Fin (gridN δ))) :=
      fun _ _ _ _ h => Fin.ext h
    calc ((Finset.univ.erase i).filter (fun j => m j = k)).card
        ≤ S.card := Finset.card_le_card_of_injOn Fin.val h_maps h_inj
      _ ≤ 4 := by
          dsimp only [S]
          have c1 := Finset.card_insert_le (i.1 + k) {i.1 - k, i.1 + (gridN δ - k), i.1 - (gridN δ - k)}
          have c2 := Finset.card_insert_le (i.1 - k) {i.1 + (gridN δ - k), i.1 - (gridN δ - k)}
          have c3 := Finset.card_insert_le (i.1 + (gridN δ - k)) {i.1 - (gridN δ - k)}
          have c4 : ({i.1 - (gridN δ - k)} : Finset ℕ).card = 1 := Finset.card_singleton _
          omega
  have h_sum_inv : ∑ j ∈ Finset.univ.erase i, (m j : ℝ)⁻¹ ≤
      4 * (harmonic (gridN δ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hm_mem (fun j => (m j : ℝ)⁻¹)]
    calc ∑ k ∈ Finset.Icc 1 (gridN δ),
          ∑ j ∈ (Finset.univ.erase i).filter (fun j => m j = k), (m j : ℝ)⁻¹
        = ∑ k ∈ Finset.Icc 1 (gridN δ),
            (((Finset.univ.erase i).filter (fun j => m j = k)).card : ℝ) * (k : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 (gridN δ), 4 * (k : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          gcongr
          exact_mod_cast h_fib k hk
      _ = 4 * ∑ k ∈ Finset.Icc 1 (gridN δ), (k : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 4 * (harmonic (gridN δ) : ℝ) := by
          congr 1
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
  have h_harm : (harmonic (gridN δ) : ℝ) ≤ 2 * Real.log (8 * Real.pi / δ) := by
    have h1 := harmonic_le_one_add_log (gridN δ)
    have hN_pos : 0 < gridN δ := gridN_pos hδ0 hδ1
    have h_log_le : Real.log (gridN δ : ℝ) ≤ Real.log (2 * Real.pi / δ) :=
      Real.log_le_log (Nat.cast_pos.mpr hN_pos) (gridN_le hδ0)
    have h_one_le : 1 ≤ Real.log (8 * Real.pi / δ) := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos 1)
      have hpi := Real.two_le_pi
      have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      rw [le_div_iff₀ hδ0]
      nlinarith
    have h_log_2 : Real.log (2 * Real.pi / δ) ≤ Real.log (8 * Real.pi / δ) := by
      apply Real.log_le_log (by positivity)
      have hpi := Real.pi_pos
      gcongr; norm_num
    linarith
  calc ∑ j ∈ Finset.univ.erase i, (|det2 (gridDir δ i) (gridDir δ j)|)⁻¹
      ≤ ∑ j ∈ Finset.univ.erase i, Real.pi / δ * (m j : ℝ)⁻¹ :=
        Finset.sum_le_sum h_term
    _ = Real.pi / δ * ∑ j ∈ Finset.univ.erase i, (m j : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ Real.pi / δ * (4 * (harmonic (gridN δ) : ℝ)) := by gcongr
    _ ≤ Real.pi / δ * (4 * (2 * Real.log (8 * Real.pi / δ))) := by gcongr
    _ = (8 * Real.pi / δ) * Real.log (8 * Real.pi / δ) := by ring
    _ ≤ (32 / δ) * Real.log (8 * Real.pi / δ) := by
        have h_log_pos : 0 ≤ Real.log (8 * Real.pi / δ) := by
          apply Real.log_nonneg
          rw [one_le_div hδ0]
          linarith [Real.two_le_pi]
        gcongr
        linarith [Real.pi_lt_four]

end PostMillenniumProblems.Analysis
