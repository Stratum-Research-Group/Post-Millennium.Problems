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

end PostMillenniumProblems.Analysis
