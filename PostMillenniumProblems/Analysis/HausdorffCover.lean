import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Finite Hausdorff Cover Extraction

Extracts a finite cover of a compact set `K` by open balls of radius `< δ` with total
`s`-dimensional content `< ε` whenever `dimH K < s`.
-/

namespace PostMillenniumProblems.Analysis

open MeasureTheory
open scoped ENNReal

theorem exists_finite_ball_cover_of_dimH_lt {α : Type*} [MetricSpace α]
    [MeasurableSpace α] [BorelSpace α]
    {K : Set α} (hK : IsCompact K) {s : ℝ} (hs0 : 0 ≤ s)
    (hdim : dimH K < ENNReal.ofReal s)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (M : ℕ) (c : Fin M → α) (r : Fin M → ℝ),
      (∀ i, 0 < r i ∧ r i < δ) ∧
      K ⊆ ⋃ i, Metric.ball (c i) (r i) ∧
      ∑ i, (2 * r i) ^ s < ε := by
  by_cases hK_empty : K = ∅
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_, by simp [hε]⟩
    rw [hK_empty]; exact Set.empty_subset _
  obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hK_empty
  let s' : NNReal := s.toNNReal
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal s hs0
  have hdim' : dimH K < (s' : ℝ≥0∞) := by
    rwa [← ENNReal.ofReal_coe_nnreal, hs']
  have hμ : μH[s] K = 0 := by
    rw [← hs']
    exact hausdorffMeasure_of_dimH_lt hdim'
  by_cases hs_zero : s = 0
  · subst hs_zero
    have h1 : (1 : ℝ≥0∞) ≤ μH[(0 : ℝ)] K := by
      calc (1 : ℝ≥0∞) = μH[(0 : ℝ)] {x₀} := by simp
        _ ≤ μH[(0 : ℝ)] K := measure_mono (Set.singleton_subset_iff.mpr hx₀)
    rw [hμ] at h1
    exact absurd h1 (by norm_num)
  have hμ_lt : μH[s] K < ENNReal.ofReal (ε / (2 * 4 ^ s)) := by
    rw [hμ]
    exact ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))
  rw [Measure.hausdorffMeasure_apply] at hμ_lt
  have h_inf := lt_of_le_of_lt (le_iSup₂ (ENNReal.ofReal (δ / 2))
    (ENNReal.ofReal_pos.mpr (by linarith))) hμ_lt
  simp only [iInf_lt_iff] at h_inf
  rcases h_inf with ⟨t, ht_cov, ht_diam, ht_sum⟩
  let η : ℕ → ℝ := fun n =>
    min (δ / 4) (((ε / (4 * 4 ^ s)) * (1 / 2) ^ (n + 1)) ^ (1 / s))
  have hη_pos : ∀ n, 0 < η n := fun n =>
    lt_min (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
  have hη_lt : ∀ n, η n < δ / 2 := fun n =>
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h_diam_ne_top : ∀ n, Metric.ediam (t n) ≠ ⊤ := fun n =>
    (lt_of_le_of_lt (ht_diam n) ENNReal.ofReal_lt_top).ne
  have h_diam_real : ∀ n, Metric.diam (t n) ≤ δ / 2 := fun n =>
    ENNReal.toReal_le_of_le_ofReal (by linarith) (ht_diam n)
  open Classical in
  let c₀ : ℕ → α := fun n =>
    if h : (t n ∩ K).Nonempty then h.choose else x₀
  let r₀ : ℕ → ℝ := fun n => Metric.diam (t n) + η n
  have h_cov_balls : K ⊆ ⋃ n : ℕ, Metric.ball (c₀ n) (r₀ n) := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht_cov hx)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hne : (t n ∩ K).Nonempty := ⟨x, hn, hx⟩
    have hc_mem : c₀ n ∈ t n := by
      simp only [c₀, hne, ↓reduceDIte]
      exact hne.choose_spec.1
    rw [Metric.mem_ball]
    calc dist x (c₀ n) ≤ Metric.diam (t n) :=
          Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr (h_diam_ne_top n)) hn hc_mem
      _ < Metric.diam (t n) + η n := lt_add_of_pos_right _ (hη_pos n)
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun n => Metric.ball (c₀ n) (r₀ n))
    (fun _ => Metric.isOpen_ball) h_cov_balls
  let e := F.equivFin
  refine ⟨F.card, fun i => c₀ (e.symm i).1, fun i => r₀ (e.symm i).1, ?_, ?_, ?_⟩
  · intro i
    refine ⟨add_pos_of_nonneg_of_pos Metric.diam_nonneg (hη_pos _), ?_⟩
    linarith [h_diam_real (e.symm i).1, hη_lt (e.symm i).1]
  · intro x hx
    obtain ⟨n, hnF, hnx⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
    exact Set.mem_iUnion.mpr ⟨e ⟨n, hnF⟩, by simpa [e] using hnx⟩
  · have h_sum_F : ∑ i : Fin F.card, (2 * r₀ (e.symm i).1) ^ s =
        ∑ n ∈ F, (2 * r₀ n) ^ s := by
      rw [← Finset.sum_coe_sort F (fun n => (2 * r₀ n) ^ s)]
      exact Fintype.sum_equiv e.symm _ _ fun i => rfl
    rw [h_sum_F]
    have h_term : ∀ n, (2 * r₀ n) ^ s ≤
        4 ^ s * (Metric.diam (t n) ^ s + (η n) ^ s) := by
      intro n
      have h_max : 2 * r₀ n ≤ 4 * max (Metric.diam (t n)) (η n) := by
        dsimp only [r₀]
        linarith [le_max_left (Metric.diam (t n)) (η n), le_max_right (Metric.diam (t n)) (η n)]
      calc (2 * r₀ n) ^ s
          ≤ (4 * max (Metric.diam (t n)) (η n)) ^ s := by gcongr
        _ = 4 ^ s * (max (Metric.diam (t n)) (η n)) ^ s := by
            rw [Real.mul_rpow (by norm_num) (le_trans Metric.diam_nonneg (le_max_left _ _))]
        _ ≤ 4 ^ s * (Metric.diam (t n) ^ s + (η n) ^ s) := by
            gcongr
            rcases max_cases (Metric.diam (t n)) (η n) with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact le_add_of_nonneg_right (Real.rpow_nonneg (hη_pos n).le s)
            · rw [hm]; exact le_add_of_nonneg_left (Real.rpow_nonneg Metric.diam_nonneg s)
    have h_diam_sum : ∑ n ∈ F, Metric.diam (t n) ^ s < ε / (2 * 4 ^ s) := by
      have h_enn : ∑ n ∈ F, ENNReal.ofReal (Metric.diam (t n) ^ s) <
          ENNReal.ofReal (ε / (2 * 4 ^ s)) := by
        calc ∑ n ∈ F, ENNReal.ofReal (Metric.diam (t n) ^ s)
            ≤ ∑ n ∈ F, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s := by
              refine Finset.sum_le_sum fun n _ => ?_
              by_cases hne : (t n).Nonempty
              · rw [iSup_pos hne, ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs0,
                  Metric.diam, ENNReal.ofReal_toReal (h_diam_ne_top n)]
              · simp [Set.not_nonempty_iff_eq_empty.mp hne, Real.zero_rpow hs_zero]
          _ ≤ ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s := sum_le_tsum F
          _ < ENNReal.ofReal (ε / (2 * 4 ^ s)) := ht_sum
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.rpow_nonneg Metric.diam_nonneg s)] at h_enn
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hε (by positivity))).mp h_enn
    have h_eta_sum : ∑ n ∈ F, (η n) ^ s < ε / (2 * 4 ^ s) := by
      have h_each : ∀ n, (η n) ^ s ≤ (ε / (4 * 4 ^ s)) * (1 / 2) ^ (n + 1) := by
        intro n
        have h1 : η n ≤ ((ε / (4 * 4 ^ s)) * (1 / 2) ^ (n + 1)) ^ (1 / s) := min_le_right _ _
        calc (η n) ^ s
            ≤ (((ε / (4 * 4 ^ s)) * (1 / 2) ^ (n + 1)) ^ (1 / s)) ^ s := by gcongr
          _ = (ε / (4 * 4 ^ s)) * (1 / 2) ^ (n + 1) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_zero, Real.rpow_one]
      have h_geom : ∑ n ∈ F, (1 / 2 : ℝ) ^ (n + 1) < 1 := by
        calc ∑ n ∈ F, (1 / 2 : ℝ) ^ (n + 1)
            ≤ ∑ n ∈ Finset.range (F.sup id + 1), (1 / 2 : ℝ) ^ (n + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)))
                (fun _ _ _ => by positivity)
          _ < 1 := by
              have h_eq : ∑ n ∈ Finset.range (F.sup id + 1), (1 / 2 : ℝ) ^ (n + 1) =
                  (1 / 2) * ∑ n ∈ Finset.range (F.sup id + 1), (1 / 2 : ℝ) ^ n := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
              rw [h_eq, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have h_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (F.sup id + 1) := by positivity
              have h_simp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (F.sup id + 1) - 1) / (1 / 2 - 1)) =
                  1 - (1 / 2 : ℝ) ^ (F.sup id + 1) := by ring
              rw [h_simp]
              linarith
      calc ∑ n ∈ F, (η n) ^ s
          ≤ ∑ n ∈ F, (ε / (4 * 4 ^ s)) * (1 / 2) ^ (n + 1) :=
            Finset.sum_le_sum fun n _ => h_each n
        _ = (ε / (4 * 4 ^ s)) * ∑ n ∈ F, (1 / 2 : ℝ) ^ (n + 1) := by rw [← Finset.mul_sum]
        _ < (ε / (4 * 4 ^ s)) * 1 := by gcongr
        _ < ε / (2 * 4 ^ s) := by
            rw [mul_one]
            exact div_lt_div_of_pos_left hε (by positivity) (by gcongr; norm_num)
    calc ∑ n ∈ F, (2 * r₀ n) ^ s
        ≤ ∑ n ∈ F, 4 ^ s * (Metric.diam (t n) ^ s + (η n) ^ s) :=
          Finset.sum_le_sum fun n _ => h_term n
      _ = 4 ^ s * (∑ n ∈ F, Metric.diam (t n) ^ s + ∑ n ∈ F, (η n) ^ s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ < 4 ^ s * (ε / (2 * 4 ^ s) + ε / (2 * 4 ^ s)) := by gcongr
      _ = ε := by field_simp; ring

end PostMillenniumProblems.Analysis
