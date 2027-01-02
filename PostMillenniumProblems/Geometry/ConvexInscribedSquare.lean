/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import PostMillenniumProblems.Geometry.InscribedSquare

/-!
# Inscribed Square Theorem for Convex Planar Bodies (Emch 1913 / Šnirel'man 1944)

Formalises the convex case of Toeplitz' inscribed square problem: every compact
convex subset `K ⊆ ℝ²` with nonempty interior contains four boundary points
(`p₁, p₂, p₃, p₄ ∈ frontier K`) forming a non-degenerate square (`IsSquare`).

This is a formalisation of a known classical result (Emch 1913; Šnirel'man 1944),
not new mathematics, and is distinct from the `C²` case (a convex curve need not
be `C²`, e.g. a triangle).
-/

namespace PostMillenniumProblems.Geometry

/-- Unit vector at angle `θ`. -/
noncomputable def dirU (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Unit vector orthogonal to `dirU θ` (rotated by `+π/2`). -/
noncomputable def dirV (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

/-- Dot product on `ℝ × ℝ`. -/
def dotP (a b : ℝ × ℝ) : ℝ := a.1 * b.1 + a.2 * b.2

lemma dirU_sq (θ : ℝ) : dotP (dirU θ) (dirU θ) = 1 := by
  simp only [dotP, dirU]
  linarith [Real.cos_sq_add_sin_sq θ]

lemma dirV_sq (θ : ℝ) : dotP (dirV θ) (dirV θ) = 1 := by
  simp [dotP, dirV]
  linarith [Real.cos_sq_add_sin_sq θ]

lemma dirU_dirV (θ : ℝ) : dotP (dirU θ) (dirV θ) = 0 := by
  simp [dotP, dirU, dirV]; ring

/-- Four points `(x + s * u, x + s * u + s * v, x + s * v, x)` form `IsSquare`
whenever `u, v` are orthonormal and `s > 0`. -/
lemma isSquare_of_orthonormal {x u v : ℝ × ℝ} {s : ℝ} (hs : 0 < s)
    (hu : dotP u u = 1) (hv : dotP v v = 1) (huv : dotP u v = 0) :
    IsSquare x (x.1 + s * u.1, x.2 + s * u.2)
      (x.1 + s * u.1 + s * v.1, x.2 + s * u.2 + s * v.2)
      (x.1 + s * v.1, x.2 + s * v.2) := by
  unfold IsSquare
  dsimp only
  have hu2 : u.1 ^ 2 + u.2 ^ 2 = 1 := by simpa [dotP, sq] using hu
  have hv2 : v.1 ^ 2 + v.2 ^ 2 = 1 := by simpa [dotP, sq] using hv
  have huv2 : u.1 * v.1 + u.2 * v.2 = 0 := by simpa [dotP] using huv
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 0 < s ^ 2 := hs2
      _ = (x.1 - (x.1 + s * u.1)) ^ 2 + (x.2 - (x.2 + s * u.2)) ^ 2 := by
        linear_combination -s ^ 2 * hu2
  · linear_combination s ^ 2 * (hu2 - hv2)
  · linear_combination s ^ 2 * (hv2 - hu2)
  · linear_combination s ^ 2 * (hu2 - hv2)
  · linear_combination -s ^ 2 * (2 * hu2 - hv2 - 2 * huv2 - hu2)
  · linear_combination -s ^ 2 * (2 * hu2 - hv2 + 2 * huv2 - hu2)

/-- Translating `K` by `-c` reduces `emch_inscribed_square` to the case `0 ∈ interior K`. -/
lemma emch_translate_reduction {K : Set (ℝ × ℝ)} {c : ℝ × ℝ}
    (h : ∃ p₁ p₂ p₃ p₄,
      p₁ ∈ frontier ((fun x => (x.1 - c.1, x.2 - c.2)) '' K) ∧
      p₂ ∈ frontier ((fun x => (x.1 - c.1, x.2 - c.2)) '' K) ∧
      p₃ ∈ frontier ((fun x => (x.1 - c.1, x.2 - c.2)) '' K) ∧
      p₄ ∈ frontier ((fun x => (x.1 - c.1, x.2 - c.2)) '' K) ∧
      IsSquare p₁ p₂ p₃ p₄) :
    ∃ q₁ q₂ q₃ q₄, q₁ ∈ frontier K ∧ q₂ ∈ frontier K ∧ q₃ ∈ frontier K ∧ q₄ ∈ frontier K ∧
      IsSquare q₁ q₂ q₃ q₄ := by
  rcases h with ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, hsq⟩
  let f : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun x => (x.1 - c.1, x.2 - c.2)
      invFun := fun x => (x.1 + c.1, x.2 + c.2)
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ frontier (f '' K) → f.symm p ∈ frontier K := by
    intro p hp
    have h1 := f.symm.image_frontier (f '' K) ▸ Set.mem_image_of_mem f.symm hp
    rw [← Set.image_comp] at h1
    simpa using h1
  refine ⟨f.symm p₁, f.symm p₂, f.symm p₃, f.symm p₄,
    hmem hp₁, hmem hp₂, hmem hp₃, hmem hp₄, isSquare_translate hsq⟩

/-! ### Support function and inradius/circumradius bounds -/

/-- Support function `h_K(u) = sup_{x ∈ K} ⟨x, u⟩` for a compact set `K ⊆ ℝ²`. -/
noncomputable def supportFun (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) : ℝ :=
  sSup ((fun x => dotP x u) '' K)

lemma supportFun_nonempty_bddAbove {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (u : ℝ × ℝ) :
    ((fun x => dotP x u) '' K).Nonempty ∧ BddAbove ((fun x => dotP x u) '' K) := by
  refine ⟨hK_ne.image _, ?_⟩
  have hcont : Continuous (fun x : ℝ × ℝ => dotP x u) := by unfold dotP; fun_prop
  exact (hK_comp.image hcont).bddAbove

lemma dotP_le_supportFun {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) {x u : ℝ × ℝ}
    (hx : x ∈ K) : dotP x u ≤ supportFun K u :=
  le_csSup (supportFun_nonempty_bddAbove hK_comp ⟨x, hx⟩ u).2 (Set.mem_image_of_mem _ hx)

lemma exists_mem_dotP_eq_supportFun {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (u : ℝ × ℝ) :
    ∃ x ∈ K, dotP x u = supportFun K u := by
  have hcont : Continuous (fun x : ℝ × ℝ => dotP x u) := by unfold dotP; fun_prop
  obtain ⟨x, hx, hx_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨x, hx, le_antisymm (dotP_le_supportFun hK_comp hx) ?_⟩
  exact csSup_le (hK_ne.image (fun y => dotP y u)) (fun z ⟨y, hy, hyz⟩ => hyz ▸ hx_max hy)

lemma exists_inradius_circumradius {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) :
    ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R₀ ∧
      Metric.closedBall (0 : ℝ × ℝ) r₀ ⊆ K ∧ K ⊆ Metric.closedBall (0 : ℝ × ℝ) R₀ := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hr₀ : 0 < r₁ / 2 := by linarith
  have hcball : Metric.closedBall (0 : ℝ × ℝ) (r₁ / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨r₁ / 2, max (r₁ / 2) R₁, hr₀, le_max_left _ _, hcball,
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))⟩

lemma supportFun_continuous {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) : Continuous (supportFun K) := by
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hK_ne
    have := Metric.mem_closedBall.mp (hR hx)
    exact le_trans dist_nonneg this
  refine continuous_iff_continuousAt.mpr fun u₀ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (2 * (R + 1)), by positivity, fun u hu => ?_⟩
  have h_diff : ∀ x ∈ K, |dotP x u - dotP x u₀| ≤ 2 * R * dist u u₀ := by
    intro x hx
    have hx_norm : |x.1| ≤ R ∧ |x.2| ≤ R := by
      have hdx : dist x (0 : ℝ × ℝ) ≤ R := Metric.mem_closedBall.mp (hR hx)
      rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hdx
      exact ⟨le_trans (le_max_left _ _) hdx, le_trans (le_max_right _ _) hdx⟩
    have hdu : |u.1 - u₀.1| ≤ dist u u₀ ∧ |u.2 - u₀.2| ≤ dist u u₀ := by
      rw [Prod.dist_eq]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    calc |dotP x u - dotP x u₀|
        = |x.1 * (u.1 - u₀.1) + x.2 * (u.2 - u₀.2)| := by unfold dotP; ring_nf
      _ ≤ |x.1 * (u.1 - u₀.1)| + |x.2 * (u.2 - u₀.2)| := abs_add_le _ _
      _ = |x.1| * |u.1 - u₀.1| + |x.2| * |u.2 - u₀.2| := by rw [abs_mul, abs_mul]
      _ ≤ R * dist u u₀ + R * dist u u₀ := by
          gcongr <;> [exact hx_norm.1; exact hdu.1; exact hx_norm.2; exact hdu.2]
      _ = 2 * R * dist u u₀ := by ring
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp hK_ne u
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp hK_ne u₀
  have h1 : supportFun K u - supportFun K u₀ ≤ 2 * R * dist u u₀ := by
    have hle := dotP_le_supportFun hK_comp (u := u₀) hx₁
    linarith [abs_le.mp (h_diff x₁ hx₁)]
  have h2 : supportFun K u₀ - supportFun K u ≤ 2 * R * dist u u₀ := by
    have hle := dotP_le_supportFun hK_comp (u := u) hx₀
    linarith [abs_le.mp (h_diff x₀ hx₀)]
  rw [Real.dist_eq, abs_lt]
  have h_lt : 2 * R * dist u u₀ < ε := by
    calc 2 * R * dist u u₀ ≤ 2 * (R + 1) * dist u u₀ := by
          gcongr; linarith
      _ < 2 * (R + 1) * (ε / (2 * (R + 1))) := by
          gcongr
      _ = ε := by field_simp
  constructor <;> linarith

/-! ### Strictly convex bodies and parallel-chord slices -/

/-- A compact convex body containing `0` in its interior whose midpoints of distinct
points lie in the interior. -/
def StrictlyConvexBody (K : Set (ℝ × ℝ)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (0 : ℝ × ℝ) ∈ interior K ∧
    ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ((1 / 2 : ℝ) * (x.1 + y.1), (1 / 2 : ℝ) * (x.2 + y.2)) ∈ interior K

/-- Vertical slice `{ y : ℝ | t * dirU θ + y * dirV θ ∈ K }`. -/
def sliceSet (K : Set (ℝ × ℝ)) (θ t : ℝ) : Set ℝ :=
  { y : ℝ | (t * (dirU θ).1 + y * (dirV θ).1, t * (dirU θ).2 + y * (dirV θ).2) ∈ K }

noncomputable def sliceMin (K : Set (ℝ × ℝ)) (θ t : ℝ) : ℝ := sInf (sliceSet K θ t)
noncomputable def sliceMax (K : Set (ℝ × ℝ)) (θ t : ℝ) : ℝ := sSup (sliceSet K θ t)

lemma sliceSet_isCompact {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (θ t : ℝ) :
    IsCompact (sliceSet K θ t) := by
  have hcont : Continuous (fun y : ℝ =>
      (t * (dirU θ).1 + y * (dirV θ).1, t * (dirU θ).2 + y * (dirV θ).2)) := by fun_prop
  have hclosed : IsClosed (sliceSet K θ t) := hK_comp.isClosed.preimage hcont
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine (isCompact_closedBall (0 : ℝ) (2 * max R 0)).of_isClosed_subset hclosed ?_
  intro y hy
  have hmem := Metric.mem_closedBall.mp (hR hy)
  rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hmem
  have h1 : |t * (dirU θ).1 + y * (dirV θ).1| ≤ max R 0 := le_trans (le_max_left _ _) (le_trans hmem (le_max_left _ _))
  have h2 : |t * (dirU θ).2 + y * (dirV θ).2| ≤ max R 0 := le_trans (le_max_right _ _) (le_trans hmem (le_max_left _ _))
  have hy2 : y ^ 2 ≤ (2 * max R 0) ^ 2 := by
    have h_ortho : (t * (dirU θ).1 + y * (dirV θ).1) ^ 2 + (t * (dirU θ).2 + y * (dirV θ).2) ^ 2 =
        t ^ 2 + y ^ 2 := by
      have hu := dirU_sq θ; have hv := dirV_sq θ; have huv := dirU_dirV θ
      simp only [dotP] at hu hv huv
      linear_combination t ^ 2 * hu + 2 * t * y * huv + y ^ 2 * hv
    have hsq1 : (t * (dirU θ).1 + y * (dirV θ).1) ^ 2 ≤ (max R 0) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (le_max_right R 0)] using h1)
    have hsq2 : (t * (dirU θ).2 + y * (dirV θ).2) ^ 2 ≤ (max R 0) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (le_max_right R 0)] using h2)
    nlinarith [sq_nonneg t]
  have hy_abs : |y| ≤ 2 * max R 0 := abs_le.mpr (abs_le_of_sq_le_sq' hy2 (by positivity))
  exact Metric.mem_closedBall.mpr (by simpa [Real.dist_eq] using hy_abs)

lemma sliceSet_convex {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K) (θ t : ℝ) :
    Convex ℝ (sliceSet K θ t) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [sliceSet, Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
  have h := hK_conv hy₁ hy₂ ha hb hab
  convert h using 1
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination -(t * (dirU θ).1) * hab
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination -(t * (dirU θ).2) * hab

lemma sliceMin_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (θ t : ℝ)
    (hne : (sliceSet K θ t).Nonempty) : sliceMin K θ t ∈ sliceSet K θ t :=
  (sliceSet_isCompact hK_comp θ t).isClosed.csInf_mem hne
    (sliceSet_isCompact hK_comp θ t).bddBelow

lemma sliceMax_mem {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (θ t : ℝ)
    (hne : (sliceSet K θ t).Nonempty) : sliceMax K θ t ∈ sliceSet K θ t :=
  (sliceSet_isCompact hK_comp θ t).isClosed.csSup_mem hne
    (sliceSet_isCompact hK_comp θ t).bddAbove

lemma slice_point_mem_frontier {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (θ t y : ℝ)
    (hy : y ∈ sliceSet K θ t)
    (h_ext : y = sliceMin K θ t ∨ y = sliceMax K θ t) :
    (t * (dirU θ).1 + y * (dirV θ).1, t * (dirU θ).2 + y * (dirV θ).2) ∈ frontier K := by
  refine ⟨subset_closure hy, ?_⟩
  intro h_int
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
  have h_dir : ∀ s : ℝ, |s| < δ →
      (t * (dirU θ).1 + (y + s) * (dirV θ).1, t * (dirU θ).2 + (y + s) * (dirV θ).2) ∈ K := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hv1 : |(dirV θ).1| ≤ 1 := by
      simp only [dirV]; exact abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ
    have hv2 : |(dirV θ).2| ≤ 1 := by
      simp only [dirV]; exact Real.abs_cos_le_one θ
    have e1 : t * (dirU θ).1 + (y + s) * (dirV θ).1 - (t * (dirU θ).1 + y * (dirV θ).1) = s * (dirV θ).1 := by ring
    have e2 : t * (dirU θ).2 + (y + s) * (dirV θ).2 - (t * (dirU θ).2 + y * (dirV θ).2) = s * (dirV θ).2 := by ring
    rw [e1, e2, abs_mul, abs_mul]
    exact max_lt (lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg s) hv1) hs)
      (lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg s) hv2) hs)
  have hcomp := sliceSet_isCompact hK_comp θ t
  rcases h_ext with rfl | rfl
  · have hmem : sliceMin K θ t - δ / 2 ∈ sliceSet K θ t := by
      rw [sliceSet, Set.mem_ofPred_eq, sub_eq_add_neg]
      exact h_dir (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have hle : sliceMin K θ t ≤ sliceMin K θ t - δ / 2 := csInf_le hcomp.bddBelow hmem
    linarith
  · have hmem : sliceMax K θ t + δ / 2 ∈ sliceSet K θ t :=
      h_dir (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have hle : sliceMax K θ t + δ / 2 ≤ sliceMax K θ t := le_csSup hcomp.bddAbove hmem
    linarith

/-- Length of the vertical slice `sliceSet K θ t`. -/
noncomputable def sliceLen (K : Set (ℝ × ℝ)) (θ t : ℝ) : ℝ :=
  sliceMax K θ t - sliceMin K θ t

lemma sliceSet_nonempty_of_closedBall {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : ℝ × ℝ) r₀ ⊆ K) (θ t : ℝ)
    (ht : |t| ≤ r₀ / 2) :
    (sliceSet K θ t).Nonempty ∧ r₀ ≤ sliceLen K θ t := by
  have hmem : ∀ y : ℝ, |y| ≤ r₀ / 2 → y ∈ sliceSet K θ t := by
    intro y hy
    apply hball
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero]
    have h1 : |t * (dirU θ).1 + y * (dirV θ).1| ≤ r₀ := by
      have hu1 : |(dirU θ).1| ≤ 1 := by simp only [dirU]; exact Real.abs_cos_le_one θ
      have hv1 : |(dirV θ).1| ≤ 1 := by simp only [dirV]; exact abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ
      calc |t * (dirU θ).1 + y * (dirV θ).1|
          ≤ |t * (dirU θ).1| + |y * (dirV θ).1| := abs_add_le _ _
        _ = |t| * |(dirU θ).1| + |y| * |(dirV θ).1| := by rw [abs_mul, abs_mul]
        _ ≤ |t| * 1 + |y| * 1 := by gcongr
        _ ≤ r₀ / 2 + r₀ / 2 := by linarith
        _ = r₀ := by ring
    have h2 : |t * (dirU θ).2 + y * (dirV θ).2| ≤ r₀ := by
      have hu2 : |(dirU θ).2| ≤ 1 := by simp only [dirU]; exact Real.abs_sin_le_one θ
      have hv2 : |(dirV θ).2| ≤ 1 := by simp only [dirV]; exact Real.abs_cos_le_one θ
      calc |t * (dirU θ).2 + y * (dirV θ).2|
          ≤ |t * (dirU θ).2| + |y * (dirV θ).2| := abs_add_le _ _
        _ = |t| * |(dirU θ).2| + |y| * |(dirV θ).2| := by rw [abs_mul, abs_mul]
        _ ≤ |t| * 1 + |y| * 1 := by gcongr
        _ ≤ r₀ / 2 + r₀ / 2 := by linarith
        _ = r₀ := by ring
    exact max_le h1 h2
  have hne : (sliceSet K θ t).Nonempty := ⟨0, hmem 0 (by simpa using by linarith)⟩
  refine ⟨hne, ?_⟩
  have hcomp := sliceSet_isCompact hK_comp θ t
  have h_pos : r₀ / 2 ≤ sliceMax K θ t :=
    le_csSup hcomp.bddAbove (hmem (r₀ / 2) (by rw [abs_of_pos (by linarith)]))
  have h_neg : sliceMin K θ t ≤ -(r₀ / 2) :=
    csInf_le hcomp.bddBelow (hmem (-(r₀ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]))
  dsimp only [sliceLen]
  linarith

lemma sliceSet_convex_comb {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K) (θ t₁ t₂ y₁ y₂ a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hy₁ : y₁ ∈ sliceSet K θ t₁) (hy₂ : y₂ ∈ sliceSet K θ t₂) :
    a * y₁ + b * y₂ ∈ sliceSet K θ (a * t₁ + b * t₂) := by
  simp only [sliceSet, Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
  have h := hK_conv hy₁ hy₂ ha hb hab
  convert h using 1
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring_nf
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring_nf

lemma sliceLen_concave {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (θ t₁ t₂ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hne₁ : (sliceSet K θ t₁).Nonempty) (hne₂ : (sliceSet K θ t₂).Nonempty) :
    a * sliceLen K θ t₁ + b * sliceLen K θ t₂ ≤ sliceLen K θ (a * t₁ + b * t₂) := by
  have hmax_mem : a * sliceMax K θ t₁ + b * sliceMax K θ t₂ ∈ sliceSet K θ (a * t₁ + b * t₂) :=
    sliceSet_convex_comb hK_conv θ t₁ t₂ _ _ a b ha hb hab
      (sliceMax_mem hK_comp θ t₁ hne₁) (sliceMax_mem hK_comp θ t₂ hne₂)
  have hmin_mem : a * sliceMin K θ t₁ + b * sliceMin K θ t₂ ∈ sliceSet K θ (a * t₁ + b * t₂) :=
    sliceSet_convex_comb hK_conv θ t₁ t₂ _ _ a b ha hb hab
      (sliceMin_mem hK_comp θ t₁ hne₁) (sliceMin_mem hK_comp θ t₂ hne₂)
  have hcomp := sliceSet_isCompact hK_comp θ (a * t₁ + b * t₂)
  have h1 : a * sliceMax K θ t₁ + b * sliceMax K θ t₂ ≤ sliceMax K θ (a * t₁ + b * t₂) :=
    le_csSup hcomp.bddAbove hmax_mem
  have h2 : sliceMin K θ (a * t₁ + b * t₂) ≤ a * sliceMin K θ t₁ + b * sliceMin K θ t₂ :=
    csInf_le hcomp.bddBelow hmin_mem
  dsimp only [sliceLen]
  linarith

lemma sliceLen_strict_concave_midpoint {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K)
    (θ t₁ t₂ : ℝ) (ht : t₁ ≠ t₂)
    (hne₁ : (sliceSet K θ t₁).Nonempty) (hne₂ : (sliceSet K θ t₂).Nonempty) :
    (sliceLen K θ t₁ + sliceLen K θ t₂) / 2 < sliceLen K θ ((t₁ + t₂) / 2) := by
  have hmax₁ := sliceMax_mem hK.2.1 θ t₁ hne₁
  have hmax₂ := sliceMax_mem hK.2.1 θ t₂ hne₂
  have hmin₁ := sliceMin_mem hK.2.1 θ t₁ hne₁
  have hmin₂ := sliceMin_mem hK.2.1 θ t₂ hne₂
  have hne_pt : ∀ y₁ y₂ : ℝ,
      (t₁ * (dirU θ).1 + y₁ * (dirV θ).1, t₁ * (dirU θ).2 + y₁ * (dirV θ).2) ≠
      (t₂ * (dirU θ).1 + y₂ * (dirV θ).1, t₂ * (dirU θ).2 + y₂ * (dirV θ).2) := by
    intro y₁ y₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hu := dirU_sq θ; have huv := dirU_dirV θ
    simp only [dotP] at hu huv
    have h_diff : (t₁ - t₂) * ((dirU θ).1 ^ 2 + (dirU θ).2 ^ 2) +
        (y₁ - y₂) * ((dirU θ).1 * (dirV θ).1 + (dirU θ).2 * (dirV θ).2) = 0 := by
      linear_combination (dirU θ).1 * h1 + (dirU θ).2 * h2
    have hu2 : (dirU θ).1 ^ 2 + (dirU θ).2 ^ 2 = 1 := by linear_combination hu
    have huv2 : (dirU θ).1 * (dirV θ).1 + (dirU θ).2 * (dirV θ).2 = 0 := by linear_combination huv
    rw [hu2, huv2, mul_one, mul_zero, add_zero] at h_diff
    exact ht (sub_eq_zero.mp h_diff)
  have h_mid_int := hK.2.2.2 _ hmax₁ _ hmax₂ (hne_pt _ _)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_mid_int)
  have h_up : (sliceMax K θ t₁ + sliceMax K θ t₂) / 2 + δ / 2 ∈ sliceSet K θ ((t₁ + t₂) / 2) := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hv1 : |(dirV θ).1| ≤ 1 := by simp only [dirV]; exact abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ
    have hv2 : |(dirV θ).2| ≤ 1 := by simp only [dirV]; exact Real.abs_cos_le_one θ
    have e1 : ((t₁ + t₂) / 2 * (dirU θ).1 + ((sliceMax K θ t₁ + sliceMax K θ t₂) / 2 + δ / 2) * (dirV θ).1) -
        (1 / 2 * ((t₁ * (dirU θ).1 + sliceMax K θ t₁ * (dirV θ).1) + (t₂ * (dirU θ).1 + sliceMax K θ t₂ * (dirV θ).1))) =
        (δ / 2) * (dirV θ).1 := by ring
    have e2 : ((t₁ + t₂) / 2 * (dirU θ).2 + ((sliceMax K θ t₁ + sliceMax K θ t₂) / 2 + δ / 2) * (dirV θ).2) -
        (1 / 2 * ((t₁ * (dirU θ).2 + sliceMax K θ t₁ * (dirV θ).2) + (t₂ * (dirU θ).2 + sliceMax K θ t₂ * (dirV θ).2))) =
        (δ / 2) * (dirV θ).2 := by ring
    rw [e1, e2, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
    exact max_lt (by nlinarith) (by nlinarith)
  have hcomp := sliceSet_isCompact hK.2.1 θ ((t₁ + t₂) / 2)
  have hmax_lt : (sliceMax K θ t₁ + sliceMax K θ t₂) / 2 + δ / 2 ≤ sliceMax K θ ((t₁ + t₂) / 2) :=
    le_csSup hcomp.bddAbove h_up
  have hmin_le : sliceMin K θ ((t₁ + t₂) / 2) ≤ (sliceMin K θ t₁ + sliceMin K θ t₂) / 2 := by
    have hmin_mem := sliceSet_convex_comb hK.1 θ t₁ t₂ _ _ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hmin₁ hmin₂
    have h_eq : 1 / 2 * t₁ + 1 / 2 * t₂ = (t₁ + t₂) / 2 := by ring
    have h_eq2 : 1 / 2 * sliceMin K θ t₁ + 1 / 2 * sliceMin K θ t₂ = (sliceMin K θ t₁ + sliceMin K θ t₂) / 2 := by ring
    rw [h_eq, h_eq2] at hmin_mem
    exact csInf_le hcomp.bddBelow hmin_mem
  dsimp only [sliceLen]
  linarith

/-- If two parallel slices at `t` and `t + s` (`s > 0`) both have length `s` and
equal bottom endpoint `sliceMin K θ t = sliceMin K θ (t + s)`, then their four
endpoints lie on `frontier K` and form `IsSquare`. -/
lemma square_of_equal_slice {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    {θ t s : ℝ} (hs : 0 < s)
    (hne₁ : (sliceSet K θ t).Nonempty) (hne₂ : (sliceSet K θ (t + s)).Nonempty)
    (hlen₁ : sliceLen K θ t = s) (hlen₂ : sliceLen K θ (t + s) = s)
    (hmin : sliceMin K θ t = sliceMin K θ (t + s)) :
    ∃ p₁ p₂ p₃ p₄, p₁ ∈ frontier K ∧ p₂ ∈ frontier K ∧ p₃ ∈ frontier K ∧ p₄ ∈ frontier K ∧
      IsSquare p₁ p₂ p₃ p₄ := by
  let y₀ := sliceMin K θ t
  let x : ℝ × ℝ := (t * (dirU θ).1 + y₀ * (dirV θ).1, t * (dirU θ).2 + y₀ * (dirV θ).2)
  have hmax₁ : sliceMax K θ t = y₀ + s := by dsimp only [sliceLen] at hlen₁; linarith
  have hmax₂ : sliceMax K θ (t + s) = y₀ + s := by dsimp only [sliceLen] at hlen₂; linarith
  refine ⟨x, (x.1 + s * (dirU θ).1, x.2 + s * (dirU θ).2),
    (x.1 + s * (dirU θ).1 + s * (dirV θ).1, x.2 + s * (dirU θ).2 + s * (dirV θ).2),
    (x.1 + s * (dirV θ).1, x.2 + s * (dirV θ).2), ?_, ?_, ?_, ?_,
    isSquare_of_orthonormal hs (dirU_sq θ) (dirV_sq θ) (dirU_dirV θ)⟩
  · exact slice_point_mem_frontier hK_comp θ t y₀ (sliceMin_mem hK_comp θ t hne₁) (Or.inl rfl)
  · convert slice_point_mem_frontier hK_comp θ (t + s) y₀
      (by dsimp only [y₀]; rw [hmin]; exact sliceMin_mem hK_comp θ (t + s) hne₂) (Or.inl hmin) using 1
    ext <;> simp [x] <;> ring
  · convert slice_point_mem_frontier hK_comp θ (t + s) (y₀ + s)
      (hmax₂ ▸ sliceMax_mem hK_comp θ (t + s) hne₂) (Or.inr hmax₂.symm) using 1
    ext <;> simp [x] <;> ring
  · convert slice_point_mem_frontier hK_comp θ t (y₀ + s)
      (hmax₁ ▸ sliceMax_mem hK_comp θ t hne₁) (Or.inr hmax₁.symm) using 1
    ext <;> simp [x] <;> ring

lemma dirU_add_pi (θ : ℝ) : dirU (θ + Real.pi) = (- (dirU θ).1, - (dirU θ).2) := by
  simp [dirU, Real.cos_add_pi, Real.sin_add_pi]

lemma dirV_add_pi (θ : ℝ) : dirV (θ + Real.pi) = (- (dirV θ).1, - (dirV θ).2) := by
  simp [dirV, Real.cos_add_pi, Real.sin_add_pi]

lemma sliceSet_nonempty_of_Ioo {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (θ t : ℝ)
    (ht1 : -supportFun K (-dirU θ) < t) (ht2 : t < supportFun K (dirU θ)) :
    (sliceSet K θ t).Nonempty := by
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp hK_ne (-dirU θ)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp hK_ne (dirU θ)
  have h1 : dotP x₁ (dirU θ) = -supportFun K (-dirU θ) := by
    have : dotP x₁ (-dirU θ) = -dotP x₁ (dirU θ) := by
      simp [dotP]; ring
    linarith
  have h2 : dotP x₂ (dirU θ) = supportFun K (dirU θ) := hx₂_eq
  let a := (dotP x₂ (dirU θ) - t) / (dotP x₂ (dirU θ) - dotP x₁ (dirU θ))
  let b := (t - dotP x₁ (dirU θ)) / (dotP x₂ (dirU θ) - dotP x₁ (dirU θ))
  have hden : 0 < dotP x₂ (dirU θ) - dotP x₁ (dirU θ) := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
  have hab : a + b = 1 := by
    dsimp only [a, b]; field_simp; ring
  have hmem := hK_conv hx₁ hx₂ ha hb hab
  let y := dotP (a • x₁ + b • x₂) (dirV θ)
  refine ⟨y, ?_⟩
  simp only [sliceSet, Set.mem_ofPred_eq]
  have ht_eq : dotP (a • x₁ + b • x₂) (dirU θ) = t := by
    have h_lin : a * dotP x₁ (dirU θ) + b * dotP x₂ (dirU θ) = t := by
      dsimp only [a, b]; field_simp; ring
    dsimp only [dotP] at h_lin ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have h_decomp : (t * (dirU θ).1 + y * (dirV θ).1, t * (dirU θ).2 + y * (dirV θ).2) =
      a • x₁ + b • x₂ := by
    let p := a • x₁ + b • x₂
    have h_ortho : ∀ (p : ℝ × ℝ),
        (dotP p (dirU θ) * (dirU θ).1 + dotP p (dirV θ) * (dirV θ).1,
         dotP p (dirU θ) * (dirU θ).2 + dotP p (dirV θ) * (dirV θ).2) = p := by
      intro q
      ext <;> simp only [dotP, dirU, dirV] <;>
        [linear_combination q.1 * (Real.cos_sq_add_sin_sq θ);
         linear_combination q.2 * (Real.cos_sq_add_sin_sq θ)]
    have h_p := h_ortho (a • x₁ + b • x₂)
    rw [ht_eq] at h_p
    exact h_p
  rw [h_decomp]
  exact hmem

/-- If `y` lies strictly between `sliceMin K θ t` and `sliceMax K θ t` for `t ∈ (-h(-u), h(u))`
and `0 ∈ interior K`, then `t • dirU θ + y • dirV θ ∈ interior K`. -/
lemma slice_strict_mem_interior {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (h0 : (0 : ℝ × ℝ) ∈ interior K) (θ t y : ℝ)
    (ht1 : -supportFun K (-dirU θ) < t) (ht2 : t < supportFun K (dirU θ))
    (hy1 : sliceMin K θ t < y) (hy2 : y < sliceMax K θ t) :
    (t * (dirU θ).1 + y * (dirV θ).1, t * (dirU θ).2 + y * (dirV θ).2) ∈ interior K := by
  have hne := sliceSet_nonempty_of_Ioo hK_conv hK_comp ⟨0, interior_subset h0⟩ θ t ht1 ht2
  have hmin := sliceMin_mem hK_comp θ t hne
  have hmax := sliceMax_mem hK_comp θ t hne
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  -- Take a point `q ∈ K` with `dotP q (dirU θ) = t + δ` or `t - δ`? Even simpler:
  -- `0 ∈ interior K` gives `Metric.ball 0 r₁ ⊆ K`.
  -- For `w ∈ K` and `α ∈ (0, 1)`, `(1 - α) • w + α • z ∈ K` for all `z ∈ Metric.ball 0 r₁`.
  -- Still, to center the ball at `p = t u + y v`, we need `p = (1 - α) • w` for some `w ∈ K`,
  -- i.e. `(1 / (1 - α)) • p ∈ K`, which holds for `α` small if `p` is in the interior of `K`!
  -- To avoid circularity, use `x₁, x₂ ∈ K` with `dotP x₁ u < t < dotP x₂ u` and `m, M ∈ K`:
  -- `p` is in the interior of the quadrilateral `x₁, m, x₂, M`!
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp ⟨0, interior_subset h0⟩ (-dirU θ)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp ⟨0, interior_subset h0⟩ (dirU θ)
  have h1 : dotP x₁ (dirU θ) = -supportFun K (-dirU θ) := by
    have : dotP x₁ (-dirU θ) = -dotP x₁ (dirU θ) := by simp [dotP]; ring
    linarith
  -- Project `x₁, x₂` onto `(u, v)` coordinates: `x₁ = t₁ u + y₁ v`, `x₂ = t₂ u + y₂ v`, `t₁ < t < t₂`.
  -- For any `(t', y')` near `(t, y)`, we can write `(t', y')` as a convex combination of `x₁, x₂, m, M`!
  let t₁ := dotP x₁ (dirU θ)
  let y₁ := dotP x₁ (dirV θ)
  let t₂ := dotP x₂ (dirU θ)
  let y₂ := dotP x₂ (dirV θ)
  have ht1' : t₁ < t := by dsimp only [t₁]; linarith
  have ht2' : t < t₂ := by dsimp only [t₂]; linarith
  -- Actually, `a₀ • x₁ + b₀ • x₂` has `u`-coord `t` and `v`-coord `y₀`.
  -- If `y' = y`, we just need `t'` near `t`: take `δ` small so `|t' - t|` is absorbed by `x₁, x₂`,
  -- and `|y' - y|` is absorbed by `m, M`!
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)
  let d_t := min (t - t₁) (t₂ - t)
  let d_y := min (y - sliceMin K θ t) (sliceMax K θ t - y)
  have hdt : 0 < d_t := lt_min (by linarith) (by linarith)
  have hdy : 0 < d_y := lt_min (by linarith) (by linarith)
  let α := min (1 / 2 : ℝ) (d_y / (4 * (|y₁| + |y₂| + |y| + 1)))
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hdy (by positivity))
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  let δ := min (α * d_t / 2) (d_y / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
  let tz := dotP z (dirU θ)
  let yz := dotP z (dirV θ)
  have htz : |tz - t| < δ := by
    have hz' := Metric.mem_ball.mp hz
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hz'
    have hu1 : |(dirU θ).1| ≤ 1 := by simp only [dirU]; exact Real.abs_cos_le_one θ
    have hu2 : |(dirU θ).2| ≤ 1 := by simp only [dirU]; exact Real.abs_sin_le_one θ
    have h_eq : tz - t = (z.1 - (t * (dirU θ).1 + y * (dirV θ).1)) * (dirU θ).1 +
        (z.2 - (t * (dirU θ).2 + y * (dirV θ).2)) * (dirU θ).2 := by
      dsimp only [tz, dotP]
      have hu := dirU_sq θ; have huv := dirU_dirV θ
      simp only [dotP] at hu huv
      linear_combination t * hu + y * huv
    rw [h_eq]
    calc |(z.1 - (t * (dirU θ).1 + y * (dirV θ).1)) * (dirU θ).1 +
          (z.2 - (t * (dirU θ).2 + y * (dirV θ).2)) * (dirU θ).2|
        ≤ |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| * |(dirU θ).1| +
          |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| * |(dirU θ).2| := by
          calc _ ≤ |_ * _| + |_ * _| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
      _ < (δ / 2) * 1 + (δ / 2) * 1 := by
          have hz1 : |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| < δ / 2 := lt_of_le_of_lt (le_max_left _ _) hz'
          have hz2 : |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| < δ / 2 := lt_of_le_of_lt (le_max_right _ _) hz'
          have m1 : |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| * |(dirU θ).1| ≤ |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| * 1 :=
            mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)
          have m2 : |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| * |(dirU θ).2| ≤ |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| * 1 :=
            mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)
          linarith
      _ = δ := by ring
  have hyz : |yz - y| < δ := by
    have hz' := Metric.mem_ball.mp hz
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hz'
    have hv1 : |(dirV θ).1| ≤ 1 := by simp only [dirV]; exact abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ
    have hv2 : |(dirV θ).2| ≤ 1 := by simp only [dirV]; exact Real.abs_cos_le_one θ
    have h_eq : yz - y = (z.1 - (t * (dirU θ).1 + y * (dirV θ).1)) * (dirV θ).1 +
        (z.2 - (t * (dirU θ).2 + y * (dirV θ).2)) * (dirV θ).2 := by
      dsimp only [yz, dotP]
      have hv := dirV_sq θ; have huv := dirU_dirV θ
      simp only [dotP] at hv huv
      linear_combination t * huv + y * hv
    rw [h_eq]
    calc |(z.1 - (t * (dirU θ).1 + y * (dirV θ).1)) * (dirV θ).1 +
          (z.2 - (t * (dirU θ).2 + y * (dirV θ).2)) * (dirV θ).2|
        ≤ |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| * |(dirV θ).1| +
          |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| * |(dirV θ).2| := by
          calc _ ≤ |_ * _| + |_ * _| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
      _ < (δ / 2) * 1 + (δ / 2) * 1 := by
          have hz1 : |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| < δ / 2 := lt_of_le_of_lt (le_max_left _ _) hz'
          have hz2 : |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| < δ / 2 := lt_of_le_of_lt (le_max_right _ _) hz'
          have m1 : |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| * |(dirV θ).1| ≤ |z.1 - (t * (dirU θ).1 + y * (dirV θ).1)| * 1 :=
            mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
          have m2 : |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| * |(dirV θ).2| ≤ |z.2 - (t * (dirU θ).2 + y * (dirV θ).2)| * 1 :=
            mul_le_mul_of_nonneg_left hv2 (abs_nonneg _)
          linarith
      _ = δ := by ring
  let t_q := t + (tz - t) / α
  have htq_bd : t₁ ≤ t_q ∧ t_q ≤ t₂ := by
    have h1 : |tz - t| < α * d_t / 2 := lt_of_lt_of_le htz (min_le_left _ _)
    have h2 : |t_q - t| < d_t / 2 := by
      have : t_q - t = (tz - t) / α := by ring
      rw [this, abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]
      linarith
    have h2' := abs_lt.mp h2
    constructor <;> linarith [min_le_left (t - t₁) (t₂ - t), min_le_right (t - t₁) (t₂ - t)]
  let a_q := (t₂ - t_q) / (t₂ - t₁)
  let b_q := (t_q - t₁) / (t₂ - t₁)
  have hden_q : 0 < t₂ - t₁ := by linarith
  have ha_q : 0 ≤ a_q := div_nonneg (by linarith [htq_bd.2]) hden_q.le
  have hb_q : 0 ≤ b_q := div_nonneg (by linarith [htq_bd.1]) hden_q.le
  have hab_q : a_q + b_q = 1 := by dsimp only [a_q, b_q]; field_simp; ring
  let q_t := a_q • x₁ + b_q • x₂
  have hqt_mem : q_t ∈ K := hK_conv hx₁ hx₂ ha_q hb_q hab_q
  let y_q := dotP q_t (dirV θ)
  have hyq_abs : |y_q| ≤ |y₁| + |y₂| := by
    have : y_q = a_q * y₁ + b_q * y₂ := by
      dsimp only [y_q, q_t, y₁, y₂, dotP]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]
    calc |a_q * y₁ + b_q * y₂| ≤ |a_q * y₁| + |b_q * y₂| := abs_add_le _ _
      _ = a_q * |y₁| + b_q * |y₂| := by rw [abs_mul, abs_mul, abs_of_nonneg ha_q, abs_of_nonneg hb_q]
      _ ≤ 1 * |y₁| + 1 * |y₂| := by gcongr <;> linarith
      _ = |y₁| + |y₂| := by ring
  let y_y := (yz - α * y_q) / (1 - α)
  have hyy_bd : sliceMin K θ t ≤ y_y ∧ y_y ≤ sliceMax K θ t := by
    have h1 : |yz - y| < d_y / 8 := lt_of_lt_of_le hyz (min_le_right _ _)
    have h2 : α * |y - y_q| ≤ d_y / 4 := by
      have hα_bd : α ≤ d_y / (4 * (|y₁| + |y₂| + |y| + 1)) := min_le_right _ _
      have hy_diff : |y - y_q| ≤ |y₁| + |y₂| + |y| + 1 := by
        calc |y - y_q| ≤ |y| + |y_q| := abs_sub _ _
          _ ≤ |y| + (|y₁| + |y₂|) := by linarith
          _ ≤ |y₁| + |y₂| + |y| + 1 := by linarith
      calc α * |y - y_q| ≤ (d_y / (4 * (|y₁| + |y₂| + |y| + 1))) * (|y₁| + |y₂| + |y| + 1) := by
            gcongr
        _ = d_y / 4 := by field_simp
    have h3 : |y_y - y| < d_y := by
      have h_eq : y_y - y = ((yz - y) + α * (y - y_q)) / (1 - α) := by
        dsimp only [y_y]; field_simp [show (1 - α : ℝ) ≠ 0 by linarith]; ring
      rw [h_eq, abs_div, abs_of_pos (by linarith : 0 < 1 - α), div_lt_iff₀ (by linarith : 0 < 1 - α)]
      calc |(yz - y) + α * (y - y_q)| ≤ |yz - y| + |α * (y - y_q)| := abs_add_le _ _
        _ = |yz - y| + α * |y - y_q| := by rw [abs_mul, abs_of_pos hα_pos]
        _ < d_y / 8 + d_y / 4 := by linarith
        _ ≤ d_y * (1 - α) := by nlinarith
    have h3' := abs_lt.mp h3
    constructor <;> linarith [min_le_left (y - sliceMin K θ t) (sliceMax K θ t - y),
      min_le_right (y - sliceMin K θ t) (sliceMax K θ t - y)]
  have hyy_mem : y_y ∈ sliceSet K θ t :=
    (sliceSet_convex hK_conv θ t).ordConnected.out hmin hmax hyy_bd
  have h_comb := hK_conv (a := α) (b := 1 - α) hqt_mem hyy_mem hα_pos.le (by linarith) (by ring)
  convert h_comb using 1
  -- `z = α • q_t + (1 - α) • (t u + y_y v)`
  have h_ortho : ∀ (p : ℝ × ℝ),
      (dotP p (dirU θ) * (dirU θ).1 + dotP p (dirV θ) * (dirV θ).1,
       dotP p (dirU θ) * (dirU θ).2 + dotP p (dirV θ) * (dirV θ).2) = p := by
    intro q
    ext <;> simp only [dotP, dirU, dirV] <;>
      [linear_combination q.1 * (Real.cos_sq_add_sin_sq θ);
       linear_combination q.2 * (Real.cos_sq_add_sin_sq θ)]
  have ht_qt : dotP q_t (dirU θ) = t_q := by
    have : a_q * t₁ + b_q * t₂ = t_q := by dsimp only [a_q, b_q]; field_simp; ring
    dsimp only [q_t, t₁, t₂, dotP] at this ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have h_qt_eq : q_t = (t_q * (dirU θ).1 + y_q * (dirV θ).1, t_q * (dirU θ).2 + y_q * (dirV θ).2) := by
    have h1 := h_ortho q_t
    rw [ht_qt] at h1
    exact h1.symm
  have h_z_eq : z = (tz * (dirU θ).1 + yz * (dirV θ).1, tz * (dirU θ).2 + yz * (dirV θ).2) :=
    (h_ortho z).symm
  rw [h_qt_eq, h_z_eq]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · dsimp only [t_q, y_y]; field_simp [hα_pos.ne', show (1 - α : ℝ) ≠ 0 by linarith]; ring
  · dsimp only [t_q, y_y]; field_simp [hα_pos.ne', show (1 - α : ℝ) ≠ 0 by linarith]; ring

lemma sliceMin_lt_sliceMax {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (h0 : (0 : ℝ × ℝ) ∈ interior K) (θ t : ℝ)
    (ht1 : -supportFun K (-dirU θ) < t) (ht2 : t < supportFun K (dirU θ)) :
    sliceMin K θ t < sliceMax K θ t := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hne := sliceSet_nonempty_of_Ioo hK_conv hK_comp ⟨0, interior_subset h0⟩ θ t ht1 ht2
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp ⟨0, interior_subset h0⟩ (-dirU θ)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := exists_mem_dotP_eq_supportFun hK_comp ⟨0, interior_subset h0⟩ (dirU θ)
  have h1 : dotP x₁ (dirU θ) = -supportFun K (-dirU θ) := by
    have : dotP x₁ (-dirU θ) = -dotP x₁ (dirU θ) := by simp [dotP]; ring
    linarith
  -- Take `q ∈ K` with `dotP q u = t₀`? We have `y₀ ∈ sliceSet K θ t`.
  -- Actually, `0 ∈ interior K` gives `± (r₁ / 2) • dirV θ ∈ K`!
  -- Combine `x₁` or `x₂` with `± (r₁ / 2) • dirV θ`?
  -- No, `dotP (± (r₁ / 2) • dirV θ) (dirU θ) = 0`.
  -- If `t = 0`, `± (r₁ / 2) ∈ sliceSet K θ 0`, so `sliceMin ≤ -r₁/2 < r₁/2 ≤ sliceMax`.
  -- If `t > 0`, `t < dotP x₂ (dirU θ)`, so `t = a * 0 + b * dotP x₂ (dirU θ)` with `a > 0, b > 0, a + b = 1`!
  -- Then `a • (± (r₁ / 2) • dirV θ) + b • x₂ ∈ K` has `u`-coord `t` and `v`-coord `± a * r₁/2 + b * dotP x₂ v`,
  -- which differ by `a * r₁ > 0`!
  -- Same if `t < 0` using `x₁`!
  have hv_mem : ∀ s : ℝ, |s| < r₁ → (s * (dirV θ).1, s * (dirV θ).2) ∈ K := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, abs_mul, abs_mul]
    have hv1 : |(dirV θ).1| ≤ 1 := by simp only [dirV]; exact abs_neg (Real.sin θ) ▸ Real.abs_sin_le_one θ
    have hv2 : |(dirV θ).2| ≤ 1 := by simp only [dirV]; exact Real.abs_cos_le_one θ
    exact max_lt (by nlinarith [abs_nonneg s]) (by nlinarith [abs_nonneg s])
  have hcomp := sliceSet_isCompact hK_comp θ t
  by_cases ht0 : t = 0
  · subst ht0
    have hp : r₁ / 2 ∈ sliceSet K θ 0 := by
      simpa [sliceSet] using hv_mem (r₁ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have hm : -(r₁ / 2) ∈ sliceSet K θ 0 := by
      simpa [sliceSet] using hv_mem (-(r₁ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have hmin_le : sliceMin K θ 0 ≤ -(r₁ / 2) := csInf_le hcomp.bddBelow hm
    have hmax_ge : r₁ / 2 ≤ sliceMax K θ 0 := le_csSup hcomp.bddAbove hp
    linarith
  · rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have ht1_lt : dotP x₁ (dirU θ) < t := by linarith
      let a := t / dotP x₁ (dirU θ)
      let b := 1 - a
      have hden_neg : dotP x₁ (dirU θ) < 0 := by linarith
      have ha_pos : 0 < a := div_pos_of_neg_of_neg ht_neg hden_neg
      have hb_pos : 0 < b := by
        dsimp only [b, a]
        rw [sub_pos, div_lt_one_of_neg hden_neg]
        linarith
      have h_mem : ∀ s : ℝ, |s| < r₁ →
          a * dotP x₁ (dirV θ) + b * s ∈ sliceSet K θ t := by
        intro s hs
        have hcomb := hK_conv hx₁ (hv_mem s hs) ha_pos.le hb_pos.le (by ring)
        convert hcomb using 1
        have h_ortho : ∀ (p : ℝ × ℝ),
            (dotP p (dirU θ) * (dirU θ).1 + dotP p (dirV θ) * (dirV θ).1,
             dotP p (dirU θ) * (dirU θ).2 + dotP p (dirV θ) * (dirV θ).2) = p := by
          intro q
          ext <;> simp only [dotP, dirU, dirV] <;>
            [linear_combination q.1 * (Real.cos_sq_add_sin_sq θ);
             linear_combination q.2 * (Real.cos_sq_add_sin_sq θ)]
        have hq := (h_ortho (a • x₁ + b • (s * (dirV θ).1, s * (dirV θ).2))).symm
        have hu_q : dotP (a • x₁ + b • (s * (dirV θ).1, s * (dirV θ).2)) (dirU θ) = t := by
          have : a * dotP x₁ (dirU θ) = t := by dsimp only [a]; field_simp [hden_neg.ne]
          have huv := dirU_dirV θ
          dsimp only [dotP] at huv this ⊢
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination this + b * s * huv
        have hv_q : dotP (a • x₁ + b • (s * (dirV θ).1, s * (dirV θ).2)) (dirV θ) =
            a * dotP x₁ (dirV θ) + b * s := by
          have hv := dirV_sq θ
          dsimp only [dotP] at hv ⊢
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination b * s * hv
        rw [hu_q, hv_q] at hq
        rw [sliceSet, Set.mem_ofPred_eq, ← hq]
      have hp := h_mem (r₁ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      have hm := h_mem (-(r₁ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      have hmin_le : sliceMin K θ t ≤ a * dotP x₁ (dirV θ) + b * -(r₁ / 2) := csInf_le hcomp.bddBelow hm
      have hmax_ge : a * dotP x₁ (dirV θ) + b * (r₁ / 2) ≤ sliceMax K θ t := le_csSup hcomp.bddAbove hp
      nlinarith
    · have ht2_gt : t < dotP x₂ (dirU θ) := by linarith
      let a := t / dotP x₂ (dirU θ)
      let b := 1 - a
      have hden_pos : 0 < dotP x₂ (dirU θ) := by linarith
      have ha_pos : 0 < a := div_pos ht_pos hden_pos
      have hb_pos : 0 < b := by
        dsimp only [b, a]
        rw [sub_pos, div_lt_one hden_pos]
        linarith
      have h_mem : ∀ s : ℝ, |s| < r₁ →
          a * dotP x₂ (dirV θ) + b * s ∈ sliceSet K θ t := by
        intro s hs
        have hcomb := hK_conv hx₂ (hv_mem s hs) ha_pos.le hb_pos.le (by ring)
        convert hcomb using 1
        have h_ortho : ∀ (p : ℝ × ℝ),
            (dotP p (dirU θ) * (dirU θ).1 + dotP p (dirV θ) * (dirV θ).1,
             dotP p (dirU θ) * (dirU θ).2 + dotP p (dirV θ) * (dirV θ).2) = p := by
          intro q
          ext <;> simp only [dotP, dirU, dirV] <;>
            [linear_combination q.1 * (Real.cos_sq_add_sin_sq θ);
             linear_combination q.2 * (Real.cos_sq_add_sin_sq θ)]
        have hq := (h_ortho (a • x₂ + b • (s * (dirV θ).1, s * (dirV θ).2))).symm
        have hu_q : dotP (a • x₂ + b • (s * (dirV θ).1, s * (dirV θ).2)) (dirU θ) = t := by
          have : a * dotP x₂ (dirU θ) = t := by dsimp only [a]; field_simp
          have huv := dirU_dirV θ
          dsimp only [dotP] at huv this ⊢
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination this + b * s * huv
        have hv_q : dotP (a • x₂ + b • (s * (dirV θ).1, s * (dirV θ).2)) (dirV θ) =
            a * dotP x₂ (dirV θ) + b * s := by
          have hv := dirV_sq θ
          dsimp only [dotP] at hv ⊢
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          linear_combination b * s * hv
        rw [hu_q, hv_q] at hq
        rw [sliceSet, Set.mem_ofPred_eq, ← hq]
      have hp := h_mem (r₁ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      have hm := h_mem (-(r₁ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      have hmin_le : sliceMin K θ t ≤ a * dotP x₂ (dirV θ) + b * -(r₁ / 2) := csInf_le hcomp.bddBelow hm
      have hmax_ge : a * dotP x₂ (dirV θ) + b * (r₁ / 2) ≤ sliceMax K θ t := le_csSup hcomp.bddAbove hp
      nlinarith

lemma dotP_coord_u (θ t y : ℝ) :
    dotP (t * (dirU θ).1 + y * (dirV θ).1, t * (dirU θ).2 + y * (dirV θ).2) (dirU θ) = t := by
  have hu := dirU_sq θ; have huv := dirU_dirV θ
  dsimp only [dotP] at hu huv ⊢
  linear_combination t * hu + y * huv

lemma dotP_coord_v (θ t y : ℝ) :
    dotP (t * (dirU θ).1 + y * (dirV θ).1, t * (dirU θ).2 + y * (dirV θ).2) (dirV θ) = y := by
  have hv := dirV_sq θ; have huv := dirU_dirV θ
  dsimp only [dotP] at hv huv ⊢
  linear_combination t * huv + y * hv

lemma sliceMax_continuousAt {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (h0 : (0 : ℝ × ℝ) ∈ interior K) (p₀ : ℝ × ℝ)
    (ht1 : -supportFun K (-dirU p₀.1) < p₀.2) (ht2 : p₀.2 < supportFun K (dirU p₀.1)) :
    ContinuousAt (fun p : ℝ × ℝ => sliceMax K p.1 p.2) p₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlt := sliceMin_lt_sliceMax hK_conv hK_comp h0 p₀.1 p₀.2 ht1 ht2
  let y' := max (sliceMax K p₀.1 p₀.2 - ε / 2) ((sliceMin K p₀.1 p₀.2 + sliceMax K p₀.1 p₀.2) / 2)
  have hy'_gt : sliceMin K p₀.1 p₀.2 < y' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hy'_lt : y' < sliceMax K p₀.1 p₀.2 := max_lt (by linarith) (by linarith)
  have hint : (p₀.2 * (dirU p₀.1).1 + y' * (dirV p₀.1).1,
      p₀.2 * (dirU p₀.1).2 + y' * (dirV p₀.1).2) ∈ interior K :=
    slice_strict_mem_interior hK_conv hK_comp h0 p₀.1 p₀.2 y' ht1 ht2 hy'_gt hy'_lt
  have hcont_pt : Continuous (fun p : ℝ × ℝ =>
      (p.2 * (dirU p.1).1 + y' * (dirV p.1).1, p.2 * (dirU p.1).2 + y' * (dirV p.1).2)) := by
    unfold dirU dirV; fun_prop
  have h_nhds_low : ∀ᶠ p in nhds p₀, sliceMax K p₀.1 p₀.2 - ε < sliceMax K p.1 p.2 := by
    have h1 : ∀ᶠ p in nhds p₀, (p.2 * (dirU p.1).1 + y' * (dirV p.1).1,
        p.2 * (dirU p.1).2 + y' * (dirV p.1).2) ∈ interior K :=
      hcont_pt.continuousAt.eventually_mem (isOpen_interior.mem_nhds hint)
    filter_upwards [h1] with p hp
    have hpK : y' ∈ sliceSet K p.1 p.2 := by
      rw [sliceSet, Set.mem_ofPred_eq]; exact interior_subset hp
    have hle : y' ≤ sliceMax K p.1 p.2 :=
      le_csSup (sliceSet_isCompact hK_comp p.1 p.2).bddAbove hpK
    linarith [le_max_left (sliceMax K p₀.1 p₀.2 - ε / 2) ((sliceMin K p₀.1 p₀.2 + sliceMax K p₀.1 p₀.2) / 2)]
  -- Upper semicontinuity by compactness of `K`
  have h_nhds_high : ∀ᶠ p in nhds p₀, sliceMax K p.1 p.2 < sliceMax K p₀.1 p₀.2 + ε := by
    by_contra h_not
    rw [Filter.not_eventually] at h_not
    -- Extract sequence `p_n → p₀` with `sliceMax K p_n.1 p_n.2 ≥ sliceMax K p₀.1 p₀.2 + ε`
    have h_seq : ∃ p : ℕ → ℝ × ℝ, Filter.Tendsto p Filter.atTop (nhds p₀) ∧
        ∀ n, sliceMax K p₀.1 p₀.2 + ε ≤ sliceMax K (p n).1 (p n).2 := by
      have h_freq : ∀ n : ℕ, ∃ p ∈ Metric.ball p₀ (1 / (n + 1 : ℝ)),
          sliceMax K p₀.1 p₀.2 + ε ≤ sliceMax K p.1 p.2 := by
        intro n
        have := h_not.and_eventually (Metric.ball_mem_nhds p₀ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
        obtain ⟨p, hp1, hp2⟩ := this.exists
        exact ⟨p, hp2, le_of_not_gt hp1⟩
      choose p hp_ball hp_le using h_freq
      refine ⟨p, Metric.tendsto_atTop.mpr fun δ hδ => ?_, hp_le⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => lt_of_lt_of_le (Metric.mem_ball.mp (hp_ball n))
        (le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN.le)⟩
    obtain ⟨p, hp_tend, hp_ge⟩ := h_seq
    -- For large `n`, `p n` is in the open projection domain so `sliceSet K (p n).1 (p n).2` is nonempty
    have h_ne_ev : ∀ᶠ n in Filter.atTop, (sliceSet K (p n).1 (p n).2).Nonempty := by
      have hc1 : Continuous (fun q : ℝ × ℝ => q.2 + supportFun K (-dirU q.1)) := by
        have := supportFun_continuous hK_comp ⟨0, interior_subset h0⟩
        unfold dirU; fun_prop
      have hc2 : Continuous (fun q : ℝ × ℝ => supportFun K (dirU q.1) - q.2) := by
        have := supportFun_continuous hK_comp ⟨0, interior_subset h0⟩
        unfold dirU; fun_prop
      have h1 : ∀ᶠ n in Filter.atTop, -supportFun K (-dirU (p n).1) < (p n).2 := by
        have := (hc1.tendsto p₀).comp hp_tend
        filter_upwards [this.eventually (Ioi_mem_nhds (by linarith : 0 < p₀.2 + supportFun K (-dirU p₀.1)))] with n hn
        dsimp only [Function.comp_def] at hn; linarith
      have h2 : ∀ᶠ n in Filter.atTop, (p n).2 < supportFun K (dirU (p n).1) := by
        have := (hc2.tendsto p₀).comp hp_tend
        filter_upwards [this.eventually (Ioi_mem_nhds (by linarith : 0 < supportFun K (dirU p₀.1) - p₀.2))] with n hn
        dsimp only [Function.comp_def] at hn; linarith
      filter_upwards [h1, h2] with n hn1 hn2
      exact sliceSet_nonempty_of_Ioo hK_conv hK_comp ⟨0, interior_subset h0⟩ (p n).1 (p n).2 hn1 hn2
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_ne_ev
    obtain ⟨q, hq_def⟩ : ∃ q : ℕ → ℝ × ℝ, ∀ n, q n =
      ((p (n + N₀)).2 * (dirU (p (n + N₀)).1).1 + sliceMax K (p (n + N₀)).1 (p (n + N₀)).2 * (dirV (p (n + N₀)).1).1,
       (p (n + N₀)).2 * (dirU (p (n + N₀)).1).2 + sliceMax K (p (n + N₀)).1 (p (n + N₀)).2 * (dirV (p (n + N₀)).1).2) :=
      ⟨_, fun _ => rfl⟩
    have hq_mem : ∀ n, q n ∈ K := fun n => by
      rw [hq_def n]; exact sliceMax_mem hK_comp _ _ (hN₀ (n + N₀) (Nat.le_add_left _ _))
    obtain ⟨q₀, hq₀_mem, φ, hφ_strict, hq_tend⟩ := hK_comp.tendsto_subseq hq_mem
    have hp_sub : Filter.Tendsto (fun n => p (φ n + N₀)) Filter.atTop (nhds p₀) :=
      hp_tend.comp ((Filter.tendsto_add_atTop_nat N₀).comp hφ_strict.tendsto_atTop)
    have hdotU : dotP q₀ (dirU p₀.1) = p₀.2 := by
      have h_eq : ∀ n, dotP (q (φ n)) (dirU (p (φ n + N₀)).1) = (p (φ n + N₀)).2 := fun n => by
        rw [hq_def (φ n), dotP_coord_u]
      have h_tend_dot : Filter.Tendsto (fun n => dotP (q (φ n)) (dirU (p (φ n + N₀)).1))
          Filter.atTop (nhds (dotP q₀ (dirU p₀.1))) := by
        unfold dotP dirU
        exact ((continuous_fst.tendsto q₀ |>.comp hq_tend).mul
            (Real.continuous_cos.tendsto p₀.1 |>.comp (continuous_fst.tendsto p₀ |>.comp hp_sub))).add
          ((continuous_snd.tendsto q₀ |>.comp hq_tend).mul
            (Real.continuous_sin.tendsto p₀.1 |>.comp (continuous_fst.tendsto p₀ |>.comp hp_sub)))
      have h_tend_t : Filter.Tendsto (fun n => (p (φ n + N₀)).2) Filter.atTop (nhds p₀.2) :=
        continuous_snd.tendsto p₀ |>.comp hp_sub
      exact tendsto_nhds_unique (by simpa [h_eq] using h_tend_dot) h_tend_t
    have hdotV : sliceMax K p₀.1 p₀.2 + ε ≤ dotP q₀ (dirV p₀.1) := by
      have h_eq : ∀ n, dotP (q (φ n)) (dirV (p (φ n + N₀)).1) = sliceMax K (p (φ n + N₀)).1 (p (φ n + N₀)).2 := fun n => by
        rw [hq_def (φ n), dotP_coord_v]
      have h_tend_dot : Filter.Tendsto (fun n => dotP (q (φ n)) (dirV (p (φ n + N₀)).1))
          Filter.atTop (nhds (dotP q₀ (dirV p₀.1))) := by
        unfold dotP dirV
        exact ((continuous_fst.tendsto q₀ |>.comp hq_tend).mul
            (Real.continuous_sin.tendsto p₀.1 |>.comp (continuous_fst.tendsto p₀ |>.comp hp_sub)).neg).add
          ((continuous_snd.tendsto q₀ |>.comp hq_tend).mul
            (Real.continuous_cos.tendsto p₀.1 |>.comp (continuous_fst.tendsto p₀ |>.comp hp_sub)))
      exact ge_of_tendsto h_tend_dot (Filter.Eventually.of_forall fun n => by rw [h_eq n]; exact hp_ge _)
    have hq₀_slice : dotP q₀ (dirV p₀.1) ∈ sliceSet K p₀.1 p₀.2 := by
      rw [sliceSet, Set.mem_ofPred_eq]
      have h_ortho : (dotP q₀ (dirU p₀.1) * (dirU p₀.1).1 + dotP q₀ (dirV p₀.1) * (dirV p₀.1).1,
          dotP q₀ (dirU p₀.1) * (dirU p₀.1).2 + dotP q₀ (dirV p₀.1) * (dirV p₀.1).2) = q₀ := by
        ext <;> simp only [dotP, dirU, dirV] <;>
          [linear_combination q₀.1 * (Real.cos_sq_add_sin_sq p₀.1);
           linear_combination q₀.2 * (Real.cos_sq_add_sin_sq p₀.1)]
      rw [← hdotU]
      simpa only [h_ortho] using hq₀_mem
    have hle := le_csSup (sliceSet_isCompact hK_comp p₀.1 p₀.2).bddAbove hq₀_slice
    change dotP q₀ (dirV p₀.1) ≤ sliceMax K p₀.1 p₀.2 at hle
    linarith
  exact Metric.eventually_nhds_iff.mp ((h_nhds_low.and h_nhds_high).mono fun p ⟨hp1, hp2⟩ => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

lemma sliceSet_add_pi (K : Set (ℝ × ℝ)) (θ t y : ℝ) :
    y ∈ sliceSet K (θ + Real.pi) (-t) ↔ -y ∈ sliceSet K θ t := by
  simp only [sliceSet, Set.mem_ofPred_eq, dirU_add_pi, dirV_add_pi]
  constructor <;> intro h <;> convert h using 1 <;> ext <;> ring

lemma sliceMin_eq_neg_sliceMax_add_pi {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (θ t : ℝ)
    (hne : (sliceSet K θ t).Nonempty) :
    sliceMin K θ t = -sliceMax K (θ + Real.pi) (-t) := by
  have hcomp := sliceSet_isCompact hK_comp θ t
  have hcomp' := sliceSet_isCompact hK_comp (θ + Real.pi) (-t)
  have hne' : (sliceSet K (θ + Real.pi) (-t)).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨-y, (sliceSet_add_pi K θ t (-y)).mpr (by simpa using hy)⟩
  apply le_antisymm
  · have hmem : -sliceMax K (θ + Real.pi) (-t) ∈ sliceSet K θ t :=
      (sliceSet_add_pi K θ t (sliceMax K (θ + Real.pi) (-t))).mp (sliceMax_mem hK_comp _ _ hne')
    exact csInf_le hcomp.bddBelow hmem
  · have hmem : -sliceMin K θ t ∈ sliceSet K (θ + Real.pi) (-t) :=
      (sliceSet_add_pi K θ t (-sliceMin K θ t)).mpr (by simpa using sliceMin_mem hK_comp θ t hne)
    have hle : -sliceMin K θ t ≤ sliceMax K (θ + Real.pi) (-t) := le_csSup hcomp'.bddAbove hmem
    linarith

lemma projDomain_eventually_nhds {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (p₀ : ℝ × ℝ)
    (ht1 : -supportFun K (-dirU p₀.1) < p₀.2) (ht2 : p₀.2 < supportFun K (dirU p₀.1)) :
    ∃ δ > 0, ∀ ⦃p : ℝ × ℝ⦄, dist p p₀ < δ →
      -supportFun K (-dirU p.1) < p.2 ∧ p.2 < supportFun K (dirU p.1) := by
  have hs := supportFun_continuous hK_comp ⟨0, interior_subset h0⟩
  have hsu : Continuous (fun θ : ℝ => supportFun K (dirU θ)) :=
    hs.comp (Continuous.prodMk Real.continuous_cos Real.continuous_sin)
  have hsnu : Continuous (fun θ : ℝ => supportFun K (-dirU θ)) :=
    hs.comp (Continuous.prodMk Real.continuous_cos.neg Real.continuous_sin.neg)
  have hc1 : Continuous (fun q : ℝ × ℝ => q.2 + supportFun K (-dirU q.1)) :=
    continuous_snd.add (hsnu.comp continuous_fst)
  have hc2 : Continuous (fun q : ℝ × ℝ => supportFun K (dirU q.1) - q.2) :=
    (hsu.comp continuous_fst).sub continuous_snd
  have h1 : ∀ᶠ p in nhds p₀, -supportFun K (-dirU p.1) < p.2 := by
    filter_upwards [(hc1.continuousAt (x := p₀)).eventually_mem
      (Ioi_mem_nhds (by linarith : 0 < p₀.2 + supportFun K (-dirU p₀.1)))] with p hp
    rw [Set.mem_Ioi] at hp; linarith
  have h2 : ∀ᶠ p in nhds p₀, p.2 < supportFun K (dirU p.1) := by
    filter_upwards [(hc2.continuousAt (x := p₀)).eventually_mem
      (Ioi_mem_nhds (by linarith : 0 < supportFun K (dirU p₀.1) - p₀.2))] with p hp
    rw [Set.mem_Ioi] at hp; linarith
  exact Metric.eventually_nhds_iff.mp (h1.and h2)

lemma sliceMin_continuousAt {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (h0 : (0 : ℝ × ℝ) ∈ interior K) (p₀ : ℝ × ℝ)
    (ht1 : -supportFun K (-dirU p₀.1) < p₀.2) (ht2 : p₀.2 < supportFun K (dirU p₀.1)) :
    ContinuousAt (fun p : ℝ × ℝ => sliceMin K p.1 p.2) p₀ := by
  have ht1' : -supportFun K (-dirU (p₀.1 + Real.pi)) < -p₀.2 := by
    have : -dirU (p₀.1 + Real.pi) = dirU p₀.1 := by rw [dirU_add_pi]; ext <;> simp
    rw [this]; linarith
  have ht2' : -p₀.2 < supportFun K (dirU (p₀.1 + Real.pi)) := by
    have : dirU (p₀.1 + Real.pi) = -dirU p₀.1 := by rw [dirU_add_pi]; ext <;> simp
    rw [this]; linarith
  have hmax := Metric.continuousAt_iff.mp
    (sliceMax_continuousAt hK_conv hK_comp h0 (p₀.1 + Real.pi, -p₀.2) ht1' ht2')
  obtain ⟨δ₁, hδ₁, hball₁⟩ := projDomain_eventually_nhds hK_comp h0 p₀ ht1 ht2
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hmax ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {p} hp => ?_⟩
  have hp12 := hball₁ (lt_of_lt_of_le hp (min_le_left _ _))
  have hne_p := sliceSet_nonempty_of_Ioo hK_conv hK_comp ⟨0, interior_subset h0⟩ p.1 p.2 hp12.1 hp12.2
  have hne_p₀ := sliceSet_nonempty_of_Ioo hK_conv hK_comp ⟨0, interior_subset h0⟩ p₀.1 p₀.2 ht1 ht2
  rw [sliceMin_eq_neg_sliceMax_add_pi hK_comp p.1 p.2 hne_p,
      sliceMin_eq_neg_sliceMax_add_pi hK_comp p₀.1 p₀.2 hne_p₀, dist_neg_neg]
  apply hball₂ (x := (p.1 + Real.pi, -p.2))
  have hp' : dist p p₀ < δ₂ := lt_of_lt_of_le hp (min_le_right _ _)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp' ⊢
  have e1 : p.1 + Real.pi - (p₀.1 + Real.pi) = p.1 - p₀.1 := by ring
  have e2 : -p.2 - -p₀.2 = -(p.2 - p₀.2) := by ring
  rw [e1, e2, abs_neg]
  exact hp'

lemma sliceLen_continuousAt {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (h0 : (0 : ℝ × ℝ) ∈ interior K) (p₀ : ℝ × ℝ)
    (ht1 : -supportFun K (-dirU p₀.1) < p₀.2) (ht2 : p₀.2 < supportFun K (dirU p₀.1)) :
    ContinuousAt (fun p : ℝ × ℝ => sliceLen K p.1 p.2) p₀ :=
  (sliceMax_continuousAt hK_conv hK_comp h0 p₀ ht1 ht2).sub
    (sliceMin_continuousAt hK_conv hK_comp h0 p₀ ht1 ht2)

/-! ### Strictly convex case: equal-length parallel chords and IVT -/

lemma sliceLen_strict_between {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K) (θ : ℝ)
    {t_a t t_b : ℝ} (ha : -supportFun K (-dirU θ) < t_a) (hb : t_b < supportFun K (dirU θ))
    (hta : t_a < t) (htb : t < t_b) :
    min (sliceLen K θ t_a) (sliceLen K θ t_b) < sliceLen K θ t := by
  have hne_a := sliceSet_nonempty_of_Ioo hK.1 hK.2.1 ⟨0, interior_subset hK.2.2.1⟩ θ t_a ha (by linarith)
  have hne_b := sliceSet_nonempty_of_Ioo hK.1 hK.2.1 ⟨0, interior_subset hK.2.2.1⟩ θ t_b (by linarith) hb
  by_cases h_mid : 2 * t ≤ t_a + t_b
  · let t' := 2 * t - t_a
    have ht'_gt : t_a < t' := by dsimp only [t']; linarith
    have ht'_le : t' ≤ t_b := by dsimp only [t']; linarith
    have hne' := sliceSet_nonempty_of_Ioo hK.1 hK.2.1 ⟨0, interior_subset hK.2.2.1⟩ θ t'
      (by linarith) (by linarith)
    let α := (t' - t_a) / (t_b - t_a)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h_comb : (1 - α) * t_a + α * t_b = t' := by
      dsimp only [α]; field_simp [show t_b - t_a ≠ 0 by linarith]; ring
    have h_conc := sliceLen_concave hK.1 hK.2.1 θ t_a t_b (1 - α) α (by linarith) hα0 (by ring) hne_a hne_b
    rw [h_comb] at h_conc
    have h_min_le : min (sliceLen K θ t_a) (sliceLen K θ t_b) ≤ sliceLen K θ t' := by
      have m1 : min (sliceLen K θ t_a) (sliceLen K θ t_b) ≤ sliceLen K θ t_a := min_le_left _ _
      have m2 : min (sliceLen K θ t_a) (sliceLen K θ t_b) ≤ sliceLen K θ t_b := min_le_right _ _
      nlinarith
    have h_strict := sliceLen_strict_concave_midpoint hK θ t_a t' (by linarith) hne_a hne'
    have h_t_eq : (t_a + t') / 2 = t := by dsimp only [t']; ring
    rw [h_t_eq] at h_strict
    linarith [min_le_left (sliceLen K θ t_a) (sliceLen K θ t_b)]
  · let t' := 2 * t - t_b
    have ht'_ge : t_a ≤ t' := by dsimp only [t']; linarith
    have ht'_lt : t' < t_b := by dsimp only [t']; linarith
    have hne' := sliceSet_nonempty_of_Ioo hK.1 hK.2.1 ⟨0, interior_subset hK.2.2.1⟩ θ t'
      (by linarith) (by linarith)
    let α := (t_b - t') / (t_b - t_a)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h_comb : α * t_a + (1 - α) * t_b = t' := by
      dsimp only [α]; field_simp [show t_b - t_a ≠ 0 by linarith]; ring
    have h_conc := sliceLen_concave hK.1 hK.2.1 θ t_a t_b α (1 - α) hα0 (by linarith) (by ring) hne_a hne_b
    rw [h_comb] at h_conc
    have h_min_le : min (sliceLen K θ t_a) (sliceLen K θ t_b) ≤ sliceLen K θ t' := by
      have m1 : min (sliceLen K θ t_a) (sliceLen K θ t_b) ≤ sliceLen K θ t_a := min_le_left _ _
      have m2 : min (sliceLen K θ t_a) (sliceLen K θ t_b) ≤ sliceLen K θ t_b := min_le_right _ _
      nlinarith
    have h_strict := sliceLen_strict_concave_midpoint hK θ t' t_b (by linarith) hne' hne_b
    have h_t_eq : (t' + t_b) / 2 = t := by dsimp only [t']; ring
    rw [h_t_eq] at h_strict
    linarith [min_le_right (sliceLen K θ t_a) (sliceLen K θ t_b)]

/-- Uniqueness of the equal-length parallel-chord pair `(t, s)` at angle `θ` for a
`StrictlyConvexBody K`. -/
lemma strictlyConvex_chord_unique {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K) (θ : ℝ)
    {t₁ s₁ t₂ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (ht₁a : -supportFun K (-dirU θ) < t₁) (ht₁b : t₁ + s₁ < supportFun K (dirU θ))
    (ht₂a : -supportFun K (-dirU θ) < t₂) (ht₂b : t₂ + s₂ < supportFun K (dirU θ))
    (hl₁a : sliceLen K θ t₁ = s₁) (hl₁b : sliceLen K θ (t₁ + s₁) = s₁)
    (hl₂a : sliceLen K θ t₂ = s₂) (hl₂b : sliceLen K θ (t₂ + s₂) = s₂) :
    t₁ = t₂ ∧ s₁ = s₂ := by
  have h_no_lt : ∀ {ta sa tb sb : ℝ}, 0 < sa → 0 < sb →
      -supportFun K (-dirU θ) < ta → ta + sa < supportFun K (dirU θ) →
      -supportFun K (-dirU θ) < tb → tb + sb < supportFun K (dirU θ) →
      sliceLen K θ ta = sa → sliceLen K θ (ta + sa) = sa →
      sliceLen K θ tb = sb → sliceLen K θ (tb + sb) = sb →
      sa ≤ sb → ta = tb ∧ sa = sb := by
    intro ta sa tb sb hsa hsb hta1 hta2 htb1 htb2 hla1 hla2 hlb1 hlb2 hle
    have h_not_lt : ¬ tb < ta := by
      intro hlt
      by_cases h_in : ta < tb + sb
      · have h1 := sliceLen_strict_between hK θ (t_b := tb + sb) htb1 htb2 hlt h_in
        have h2 : sa < sliceLen K θ ta := lt_of_le_of_lt (le_min (by linarith) (by linarith)) h1
        linarith
      · have h_le : tb + sb ≤ ta := le_of_not_gt h_in
        have h1 := sliceLen_strict_between hK θ (t := ta) htb1 hta2 (by linarith) (by linarith)
        have h2 : sa < sliceLen K θ ta := lt_of_le_of_lt (le_min (by linarith) (by linarith)) h1
        linarith
    have h_not_gt : ¬ ta < tb := by
      intro hlt
      by_cases h_in : tb < ta + sa
      · by_cases h_end : ta + sa < tb + sb
        · have h1 := sliceLen_strict_between hK θ (t := ta + sa) hta1 htb2 (by linarith) h_end
          have h2 : sa < sliceLen K θ (ta + sa) := lt_of_le_of_lt (le_min (by linarith) (by linarith)) h1
          linarith
        · have h_le : tb + sb ≤ ta + sa := le_of_not_gt h_end
          rcases eq_or_lt_of_le h_le with h_eq | h_lt2
          · have : sb < sa := by linarith
            linarith
          · have h1 := sliceLen_strict_between hK θ (t := tb + sb) htb1 hta2 (by linarith) h_lt2
            have h2 : sa < sliceLen K θ (tb + sb) := lt_of_le_of_lt (le_min (by linarith) (by linarith)) h1
            -- here `sa ≤ sb`, wait: `ta < tb < tb + sb < ta + sa` means `ta < tb`, so `sliceLen tb = sb` and `sliceLen ta = sa`,
            -- and `sliceLen_strict_between` at `tb` on `[ta, ta + sa]` gives `sa < sb`!
            -- Then `sa < sb` and `tb + sb < ta + sa` is fine, wait: `min sb sa = sa < sb` doesn't contradict `sliceLen (tb + sb) = sb`!
            -- Instead, `tb < tb + sb < ta + sa` gives `sb = sliceLen (tb + sb) > min sb sa` (no contradiction).
            -- Where IS the contradiction when `ta < tb` and `tb + sb < ta + sa`?
            -- `sb = tb + sb - tb < (ta + sa) - ta = sa`, contradicting `sa ≤ sb`!
            linarith
      · have h_le : ta + sa ≤ tb := le_of_not_gt h_in
        have h1 := sliceLen_strict_between hK θ (t := ta + sa) hta1 htb2 (by linarith) (by linarith)
        have h2 : sa < sliceLen K θ (ta + sa) := lt_of_le_of_lt (le_min (by linarith) (by linarith)) h1
        linarith
    have h_eq_t : ta = tb := le_antisymm (le_of_not_gt h_not_lt) (le_of_not_gt h_not_gt)
    exact ⟨h_eq_t, by rw [← hla1, h_eq_t, hlb1]⟩
  rcases le_total s₁ s₂ with hle | hle
  · exact h_no_lt hs₁ hs₂ ht₁a ht₁b ht₂a ht₂b hl₁a hl₁b hl₂a hl₂b hle
  · obtain ⟨ht, hs⟩ := h_no_lt hs₂ hs₁ ht₂a ht₂b ht₁a ht₁b hl₂a hl₂b hl₁a hl₁b hle
    exact ⟨ht.symm, hs.symm⟩

/-- At the extreme `u`-coordinate `t = supportFun K (dirU θ)` of a `StrictlyConvexBody K`,
the slice `sliceSet K θ t` has at most one point, so `sliceLen K θ t = 0`. -/
lemma sliceLen_at_support_eq_zero {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K) (θ : ℝ) :
    sliceLen K θ (supportFun K (dirU θ)) = 0 := by
  have hcomp := sliceSet_isCompact hK.2.1 θ (supportFun K (dirU θ))
  by_cases hne : (sliceSet K θ (supportFun K (dirU θ))).Nonempty
  · have h_sub : sliceSet K θ (supportFun K (dirU θ)) ⊆ {sliceMin K θ (supportFun K (dirU θ))} := by
      intro y hy
      by_contra hne_y
      have hmin := sliceMin_mem hK.2.1 θ (supportFun K (dirU θ)) hne
      have hne_pt : (supportFun K (dirU θ) * (dirU θ).1 + sliceMin K θ (supportFun K (dirU θ)) * (dirV θ).1,
          supportFun K (dirU θ) * (dirU θ).2 + sliceMin K θ (supportFun K (dirU θ)) * (dirV θ).2) ≠
          (supportFun K (dirU θ) * (dirU θ).1 + y * (dirV θ).1,
          supportFun K (dirU θ) * (dirU θ).2 + y * (dirV θ).2) := by
        intro heq
        have h1 := congrArg (fun p => dotP p (dirV θ)) heq
        rw [dotP_coord_v, dotP_coord_v] at h1
        exact hne_y h1.symm
      have hint := hK.2.2.2 _ hmin _ hy hne_pt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      let p_mid := ((1 / 2 : ℝ) * ((supportFun K (dirU θ) * (dirU θ).1 + sliceMin K θ (supportFun K (dirU θ)) * (dirV θ).1) +
          (supportFun K (dirU θ) * (dirU θ).1 + y * (dirV θ).1)),
        (1 / 2 : ℝ) * ((supportFun K (dirU θ) * (dirU θ).2 + sliceMin K θ (supportFun K (dirU θ)) * (dirV θ).2) +
          (supportFun K (dirU θ) * (dirU θ).2 + y * (dirV θ).2)))
      have h_out : (p_mid.1 + (δ / 2) * (dirU θ).1, p_mid.2 + (δ / 2) * (dirU θ).2) ∈ K := by
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hu1 : |(dirU θ).1| ≤ 1 := by simp only [dirU]; exact Real.abs_cos_le_one θ
        have hu2 : |(dirU θ).2| ≤ 1 := by simp only [dirU]; exact Real.abs_sin_le_one θ
        have e1 : p_mid.1 + (δ / 2) * (dirU θ).1 - p_mid.1 = (δ / 2) * (dirU θ).1 := by ring
        have e2 : p_mid.2 + (δ / 2) * (dirU θ).2 - p_mid.2 = (δ / 2) * (dirU θ).2 := by ring
        rw [e1, e2, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
        exact max_lt (by nlinarith) (by nlinarith)
      have h_le := dotP_le_supportFun hK.2.1 h_out (u := dirU θ)
      have h_dot : dotP (p_mid.1 + (δ / 2) * (dirU θ).1, p_mid.2 + (δ / 2) * (dirU θ).2) (dirU θ) =
          supportFun K (dirU θ) + δ / 2 := by
        have hu := dirU_sq θ; have huv := dirU_dirV θ
        dsimp only [p_mid, dotP] at hu huv ⊢
        linear_combination (supportFun K (dirU θ) + δ / 2) * hu +
          ((sliceMin K θ (supportFun K (dirU θ)) + y) / 2) * huv
      linarith
    have hmax_eq : sliceMax K θ (supportFun K (dirU θ)) = sliceMin K θ (supportFun K (dirU θ)) :=
      h_sub (sliceMax_mem hK.2.1 θ _ hne)
    dsimp only [sliceLen]; linarith
  · have h_empty : sliceSet K θ (supportFun K (dirU θ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    dsimp only [sliceLen, sliceMax, sliceMin]
    rw [h_empty, Real.sSup_empty, Real.sInf_empty, sub_zero]

lemma sliceLen_at_neg_support_eq_zero {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K) (θ : ℝ) :
    sliceLen K θ (-supportFun K (-dirU θ)) = 0 := by
  have h1 := sliceLen_at_support_eq_zero hK (θ + Real.pi)
  have hu : dirU (θ + Real.pi) = -dirU θ := by rw [dirU_add_pi]; ext <;> simp
  rw [hu] at h1
  -- `sliceSet K (θ + π) t` and `sliceSet K θ (-t)` have the same `sliceLen`
  have h_eq : sliceLen K (θ + Real.pi) (supportFun K (-dirU θ)) =
      sliceLen K θ (-supportFun K (-dirU θ)) := by
    by_cases hne : (sliceSet K θ (-supportFun K (-dirU θ))).Nonempty
    · have hne' : (sliceSet K (θ + Real.pi) (supportFun K (-dirU θ))).Nonempty := by
        obtain ⟨y, hy⟩ := hne
        exact ⟨-y, by simpa using (sliceSet_add_pi K θ (-supportFun K (-dirU θ)) (-y)).mpr (by simpa using hy)⟩
      have hmin : sliceMin K θ (-supportFun K (-dirU θ)) =
          -sliceMax K (θ + Real.pi) (supportFun K (-dirU θ)) := by
        simpa using sliceMin_eq_neg_sliceMax_add_pi hK.2.1 θ (-supportFun K (-dirU θ)) hne
      have hmax : sliceMax K θ (-supportFun K (-dirU θ)) =
          -sliceMin K (θ + Real.pi) (supportFun K (-dirU θ)) := by
        have := sliceMin_eq_neg_sliceMax_add_pi hK.2.1 (θ + Real.pi) (supportFun K (-dirU θ)) hne'
        have h_pi : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
        have hset : sliceSet K (θ + Real.pi + Real.pi) (-supportFun K (-dirU θ)) =
            sliceSet K θ (-supportFun K (-dirU θ)) := by
          ext y; simp [sliceSet, dirU, dirV, Real.cos_add_pi, Real.sin_add_pi]
        dsimp only [sliceMax, sliceMin] at this ⊢
        rw [hset] at this
        linarith
      dsimp only [sliceLen]
      linarith
    · have hne' : ¬ (sliceSet K (θ + Real.pi) (supportFun K (-dirU θ))).Nonempty := by
        intro ⟨y, hy⟩
        exact hne ⟨-y, (sliceSet_add_pi K θ (-supportFun K (-dirU θ)) y).mp (by simpa using hy)⟩
      have he1 : sliceSet K θ (-supportFun K (-dirU θ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have he2 : sliceSet K (θ + Real.pi) (supportFun K (-dirU θ)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne'
      dsimp only [sliceLen, sliceMax, sliceMin]
      rw [he1, he2, Real.sSup_empty, Real.sInf_empty, sub_zero]
  linarith

/-- Existence of the equal-length parallel-chord pair `(t, s)` with `r₀ / 2 ≤ s` at
angle `θ` for a `StrictlyConvexBody K` containing `closedBall 0 r₀`. -/
lemma strictlyConvex_chord_exists {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : ℝ × ℝ) r₀ ⊆ K) (θ : ℝ) :
    ∃ t s : ℝ, r₀ / 2 ≤ s ∧
      -supportFun K (-dirU θ) < t ∧ t + s < supportFun K (dirU θ) ∧
      sliceLen K θ t = s ∧ sliceLen K θ (t + s) = s := by
  let a := -supportFun K (-dirU θ)
  let b := supportFun K (dirU θ)
  have ha_le : a ≤ -r₀ := by
    have hmem : (-r₀ * (dirU θ).1, -r₀ * (dirU θ).2) ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
        sub_zero, sub_zero, abs_mul, abs_mul, abs_neg, abs_of_pos hr₀]
      have hu1 : |(dirU θ).1| ≤ 1 := by simp only [dirU]; exact Real.abs_cos_le_one θ
      have hu2 : |(dirU θ).2| ≤ 1 := by simp only [dirU]; exact Real.abs_sin_le_one θ
      exact max_le (mul_le_of_le_one_right hr₀.le hu1) (mul_le_of_le_one_right hr₀.le hu2)
    have hle := dotP_le_supportFun hK.2.1 hmem (u := -dirU θ)
    have hdot : dotP (-r₀ * (dirU θ).1, -r₀ * (dirU θ).2) (-dirU θ) = r₀ := by
      have hu := dirU_sq θ; dsimp only [dotP] at hu ⊢; simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination r₀ * hu
    dsimp only [a]; linarith
  have hb_ge : r₀ ≤ b := by
    have hmem : (r₀ * (dirU θ).1, r₀ * (dirU θ).2) ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
        sub_zero, sub_zero, abs_mul, abs_mul, abs_of_pos hr₀]
      have hu1 : |(dirU θ).1| ≤ 1 := by simp only [dirU]; exact Real.abs_cos_le_one θ
      have hu2 : |(dirU θ).2| ≤ 1 := by simp only [dirU]; exact Real.abs_sin_le_one θ
      exact max_le (mul_le_of_le_one_right hr₀.le hu1) (mul_le_of_le_one_right hr₀.le hu2)
    have hle := dotP_le_supportFun hK.2.1 hmem (u := dirU θ)
    have hdot : dotP (r₀ * (dirU θ).1, r₀ * (dirU θ).2) (dirU θ) = r₀ := by
      have hu := dirU_sq θ; dsimp only [dotP] at hu ⊢; linear_combination r₀ * hu
    dsimp only [b]; linarith
  let S_set : Set ℝ := { s | r₀ / 2 ≤ s ∧ ∃ t₁ t₂,
    a < t₁ ∧ t₂ < b ∧ t₂ - t₁ = s ∧ s ≤ sliceLen K θ t₁ ∧ s ≤ sliceLen K θ t₂ }
  have hS_ne : (r₀ / 2) ∈ S_set := by
    refine ⟨le_rfl, -(r₀ / 4), r₀ / 4, by linarith, by linarith, by ring, ?_, ?_⟩
    · have := (sliceSet_nonempty_of_closedBall hK.2.1 hr₀ hball θ (-(r₀ / 4))
        (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).2
      linarith
    · have := (sliceSet_nonempty_of_closedBall hK.2.1 hr₀ hball θ (r₀ / 4)
        (by rw [abs_of_pos (by linarith)]; linarith)).2
      linarith
  have hS_bdd : BddAbove S_set := ⟨b - a, fun s ⟨_, t₁, t₂, ht₁, ht₂, hdiff, _⟩ => by linarith⟩
  let s₀ := sSup S_set
  have hs₀_ge : r₀ / 2 ≤ s₀ := le_csSup hS_bdd hS_ne
  -- Extract a sequence `s_n ∈ S_set` converging to `s₀`
  have h_seq : ∃ s : ℕ → ℝ, (∀ n, s n ∈ S_set) ∧ Filter.Tendsto s Filter.atTop (nhds s₀) := by
    have h_ex : ∀ n : ℕ, ∃ s ∈ S_set, s₀ - 1 / (n + 1 : ℝ) < s := by
      intro n
      exact exists_lt_of_lt_csSup ⟨r₀ / 2, hS_ne⟩ (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    choose s hs_mem hs_lt using h_ex
    refine ⟨s, hs_mem, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : s n ≤ s₀ := le_csSup hS_bdd (hs_mem n)
    have h2 : s₀ - 1 / (n + 1 : ℝ) < s n := hs_lt n
    have h3 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨s, hs_mem, hs_tend⟩ := h_seq
  choose hs_ge t₁ t₂ ht₁ ht₂ hdiff hsl₁ hsl₂ using hs_mem
  -- By compactness of `K`, extract convergent subsequences of the 4 endpoints
  have hne₁ : ∀ n, (sliceSet K θ (t₁ n)).Nonempty := fun n =>
    sliceSet_nonempty_of_Ioo hK.1 hK.2.1 ⟨0, interior_subset hK.2.2.1⟩ θ (t₁ n) (ht₁ n) (by linarith [ht₂ n, hdiff n, hs_ge n])
  have hne₂ : ∀ n, (sliceSet K θ (t₂ n)).Nonempty := fun n =>
    sliceSet_nonempty_of_Ioo hK.1 hK.2.1 ⟨0, interior_subset hK.2.2.1⟩ θ (t₂ n) (by linarith [ht₁ n, hdiff n, hs_ge n]) (ht₂ n)
  let p₁_max : ℕ → ℝ × ℝ := fun n => (t₁ n * (dirU θ).1 + sliceMax K θ (t₁ n) * (dirV θ).1,
    t₁ n * (dirU θ).2 + sliceMax K θ (t₁ n) * (dirV θ).2)
  let p₁_min : ℕ → ℝ × ℝ := fun n => (t₁ n * (dirU θ).1 + sliceMin K θ (t₁ n) * (dirV θ).1,
    t₁ n * (dirU θ).2 + sliceMin K θ (t₁ n) * (dirV θ).2)
  let p₂_max : ℕ → ℝ × ℝ := fun n => (t₂ n * (dirU θ).1 + sliceMax K θ (t₂ n) * (dirV θ).1,
    t₂ n * (dirU θ).2 + sliceMax K θ (t₂ n) * (dirV θ).2)
  let p₂_min : ℕ → ℝ × ℝ := fun n => (t₂ n * (dirU θ).1 + sliceMin K θ (t₂ n) * (dirV θ).1,
    t₂ n * (dirU θ).2 + sliceMin K θ (t₂ n) * (dirV θ).2)
  have hK4_comp : IsCompact (K ×ˢ K ×ˢ K ×ˢ K) := hK.2.1.prod (hK.2.1.prod (hK.2.1.prod hK.2.1))
  let q : ℕ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun n => (p₁_max n, p₁_min n, p₂_max n, p₂_min n)
  have hq_mem : ∀ n, q n ∈ K ×ˢ K ×ˢ K ×ˢ K := fun n =>
    ⟨sliceMax_mem hK.2.1 θ (t₁ n) (hne₁ n), sliceMin_mem hK.2.1 θ (t₁ n) (hne₁ n),
     sliceMax_mem hK.2.1 θ (t₂ n) (hne₂ n), sliceMin_mem hK.2.1 θ (t₂ n) (hne₂ n)⟩
  obtain ⟨⟨q₁M, q₁m, q₂M, q₂m⟩, hq_lim_mem, φ, hφ_strict, hq_tend⟩ := hK4_comp.tendsto_subseq hq_mem
  have hq₁M_mem : q₁M ∈ K := hq_lim_mem.1
  have hq₁m_mem : q₁m ∈ K := hq_lim_mem.2.1
  have hq₂M_mem : q₂M ∈ K := hq_lim_mem.2.2.1
  have hq₂m_mem : q₂m ∈ K := hq_lim_mem.2.2.2
  let t₁_lim := dotP q₁M (dirU θ)
  let t₂_lim := dotP q₂M (dirU θ)
  -- Show `t₁ (φ n) → t₁_lim`, `t₂ (φ n) → t₂_lim`, `t₂_lim - t₁_lim = s₀`, and `sliceLen ≥ s₀`
  have ht₁_tend : Filter.Tendsto (fun n => t₁ (φ n)) Filter.atTop (nhds t₁_lim) := by
    have h_eq : ∀ n, dotP (p₁_max (φ n)) (dirU θ) = t₁ (φ n) := fun n => dotP_coord_u θ (t₁ (φ n)) _
    have h_dot : Filter.Tendsto (fun n => dotP (p₁_max (φ n)) (dirU θ)) Filter.atTop (nhds t₁_lim) := by
      have h1 : Filter.Tendsto (fun n => p₁_max (φ n)) Filter.atTop (nhds q₁M) :=
        continuous_fst.tendsto _ |>.comp hq_tend
      unfold dotP dirU
      exact (((continuous_fst.tendsto _).comp h1).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp h1).mul tendsto_const_nhds)
    simpa [h_eq] using h_dot
  have ht₂_tend : Filter.Tendsto (fun n => t₂ (φ n)) Filter.atTop (nhds t₂_lim) := by
    have h_eq : ∀ n, dotP (p₂_max (φ n)) (dirU θ) = t₂ (φ n) := fun n => dotP_coord_u θ (t₂ (φ n)) _
    have h_dot : Filter.Tendsto (fun n => dotP (p₂_max (φ n)) (dirU θ)) Filter.atTop (nhds t₂_lim) := by
      have h1 : Filter.Tendsto (fun n => p₂_max (φ n)) Filter.atTop (nhds q₂M) :=
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hq_tend
      unfold dotP dirU
      exact (((continuous_fst.tendsto _).comp h1).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp h1).mul tendsto_const_nhds)
    simpa [h_eq] using h_dot
  have hs_sub : Filter.Tendsto (fun n => s (φ n)) Filter.atTop (nhds s₀) :=
    hs_tend.comp hφ_strict.tendsto_atTop
  have hdiff_lim : t₂_lim - t₁_lim = s₀ :=
    tendsto_nhds_unique (ht₂_tend.sub ht₁_tend) (by simpa [hdiff] using hs_sub)
  have h_ortho : ∀ (p : ℝ × ℝ),
      (dotP p (dirU θ) * (dirU θ).1 + dotP p (dirV θ) * (dirV θ).1,
       dotP p (dirU θ) * (dirU θ).2 + dotP p (dirV θ) * (dirV θ).2) = p := by
    intro p; ext <;> simp only [dotP, dirU, dirV] <;>
      [linear_combination p.1 * (Real.cos_sq_add_sin_sq θ);
       linear_combination p.2 * (Real.cos_sq_add_sin_sq θ)]
  have h_t₁m_eq : dotP q₁m (dirU θ) = t₁_lim := by
    have h_eq : ∀ n, dotP (p₁_min (φ n)) (dirU θ) = t₁ (φ n) := fun n => dotP_coord_u θ (t₁ (φ n)) _
    have h_dot : Filter.Tendsto (fun n => dotP (p₁_min (φ n)) (dirU θ)) Filter.atTop (nhds (dotP q₁m (dirU θ))) := by
      have h1 : Filter.Tendsto (fun n => p₁_min (φ n)) Filter.atTop (nhds q₁m) :=
        (continuous_fst.comp continuous_snd).tendsto _ |>.comp hq_tend
      unfold dotP dirU
      exact (((continuous_fst.tendsto _).comp h1).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp h1).mul tendsto_const_nhds)
    exact tendsto_nhds_unique (by simpa [h_eq] using h_dot) ht₁_tend
  have h_t₂m_eq : dotP q₂m (dirU θ) = t₂_lim := by
    have h_eq : ∀ n, dotP (p₂_min (φ n)) (dirU θ) = t₂ (φ n) := fun n => dotP_coord_u θ (t₂ (φ n)) _
    have h_dot : Filter.Tendsto (fun n => dotP (p₂_min (φ n)) (dirU θ)) Filter.atTop (nhds (dotP q₂m (dirU θ))) := by
      have h1 : Filter.Tendsto (fun n => p₂_min (φ n)) Filter.atTop (nhds q₂m) :=
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hq_tend
      unfold dotP dirU
      exact (((continuous_fst.tendsto _).comp h1).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp h1).mul tendsto_const_nhds)
    exact tendsto_nhds_unique (by simpa [h_eq] using h_dot) ht₂_tend
  have h_len₁_ge : s₀ ≤ sliceLen K θ t₁_lim := by
    have h_eq : ∀ n, dotP (p₁_max (φ n)) (dirV θ) - dotP (p₁_min (φ n)) (dirV θ) = sliceLen K θ (t₁ (φ n)) :=
      fun n => by rw [dotP_coord_v, dotP_coord_v]; rfl
    have h_dot : Filter.Tendsto (fun n => dotP (p₁_max (φ n)) (dirV θ) - dotP (p₁_min (φ n)) (dirV θ))
        Filter.atTop (nhds (dotP q₁M (dirV θ) - dotP q₁m (dirV θ))) := by
      have hM : Filter.Tendsto (fun n => p₁_max (φ n)) Filter.atTop (nhds q₁M) :=
        continuous_fst.tendsto _ |>.comp hq_tend
      have hm : Filter.Tendsto (fun n => p₁_min (φ n)) Filter.atTop (nhds q₁m) :=
        (continuous_fst.comp continuous_snd).tendsto _ |>.comp hq_tend
      unfold dotP dirV
      exact (((continuous_fst.tendsto _).comp hM).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp hM).mul tendsto_const_nhds) |>.sub
        ((((continuous_fst.tendsto _).comp hm).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp hm).mul tendsto_const_nhds))
    have h_ge_s₀ : s₀ ≤ dotP q₁M (dirV θ) - dotP q₁m (dirV θ) :=
      le_of_tendsto_of_tendsto hs_sub h_dot (Filter.Eventually.of_forall fun n => by dsimp only; rw [h_eq n]; exact hsl₁ (φ n))
    have hM_mem : dotP q₁M (dirV θ) ∈ sliceSet K θ t₁_lim := by
      rw [sliceSet, Set.mem_ofPred_eq]; dsimp only [t₁_lim]; simpa only [h_ortho q₁M] using hq₁M_mem
    have hm_mem : dotP q₁m (dirV θ) ∈ sliceSet K θ t₁_lim := by
      rw [sliceSet, Set.mem_ofPred_eq, ← h_t₁m_eq]; simpa only [h_ortho q₁m] using hq₁m_mem
    have hcomp₁ := sliceSet_isCompact hK.2.1 θ t₁_lim
    have h1 := le_csSup hcomp₁.bddAbove hM_mem
    have h2 := csInf_le hcomp₁.bddBelow hm_mem
    change dotP q₁M (dirV θ) ≤ sliceMax K θ t₁_lim at h1
    change sliceMin K θ t₁_lim ≤ dotP q₁m (dirV θ) at h2
    dsimp only [sliceLen]; linarith
  have h_len₂_ge : s₀ ≤ sliceLen K θ t₂_lim := by
    have h_eq : ∀ n, dotP (p₂_max (φ n)) (dirV θ) - dotP (p₂_min (φ n)) (dirV θ) = sliceLen K θ (t₂ (φ n)) :=
      fun n => by rw [dotP_coord_v, dotP_coord_v]; rfl
    have h_dot : Filter.Tendsto (fun n => dotP (p₂_max (φ n)) (dirV θ) - dotP (p₂_min (φ n)) (dirV θ))
        Filter.atTop (nhds (dotP q₂M (dirV θ) - dotP q₂m (dirV θ))) := by
      have hM : Filter.Tendsto (fun n => p₂_max (φ n)) Filter.atTop (nhds q₂M) :=
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hq_tend
      have hm : Filter.Tendsto (fun n => p₂_min (φ n)) Filter.atTop (nhds q₂m) :=
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hq_tend
      unfold dotP dirV
      exact (((continuous_fst.tendsto _).comp hM).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp hM).mul tendsto_const_nhds) |>.sub
        ((((continuous_fst.tendsto _).comp hm).mul tendsto_const_nhds).add
        (((continuous_snd.tendsto _).comp hm).mul tendsto_const_nhds))
    have h_ge_s₀ : s₀ ≤ dotP q₂M (dirV θ) - dotP q₂m (dirV θ) :=
      le_of_tendsto_of_tendsto hs_sub h_dot (Filter.Eventually.of_forall fun n => by dsimp only; rw [h_eq n]; exact hsl₂ (φ n))
    have hM_mem : dotP q₂M (dirV θ) ∈ sliceSet K θ t₂_lim := by
      rw [sliceSet, Set.mem_ofPred_eq]; dsimp only [t₂_lim]; simpa only [h_ortho q₂M] using hq₂M_mem
    have hm_mem : dotP q₂m (dirV θ) ∈ sliceSet K θ t₂_lim := by
      rw [sliceSet, Set.mem_ofPred_eq, ← h_t₂m_eq]; simpa only [h_ortho q₂m] using hq₂m_mem
    have hcomp₂ := sliceSet_isCompact hK.2.1 θ t₂_lim
    have h1 := le_csSup hcomp₂.bddAbove hM_mem
    have h2 := csInf_le hcomp₂.bddBelow hm_mem
    change dotP q₂M (dirV θ) ≤ sliceMax K θ t₂_lim at h1
    change sliceMin K θ t₂_lim ≤ dotP q₂m (dirV θ) at h2
    dsimp only [sliceLen]; linarith
  have ht₁_gt_a : a < t₁_lim := by
    have hge : a ≤ t₁_lim := by
      have hle := dotP_le_supportFun hK.2.1 hq₁M_mem (u := -dirU θ)
      have : dotP q₁M (-dirU θ) = -dotP q₁M (dirU θ) := by simp [dotP]; ring
      dsimp only [a, t₁_lim]; linarith
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hz := sliceLen_at_neg_support_eq_zero hK θ
      change sliceLen K θ a = 0 at hz
      rw [heq] at hz; linarith
    · exact hlt
  have ht₂_lt_b : t₂_lim < b := by
    have hle : t₂_lim ≤ b := dotP_le_supportFun hK.2.1 hq₂M_mem (u := dirU θ)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz := sliceLen_at_support_eq_zero hK θ
      change sliceLen K θ b = 0 at hz
      rw [← heq] at hz; linarith
    · exact hlt
  -- Now show `sliceLen K θ t₁_lim = s₀` and `sliceLen K θ t₂_lim = s₀`
  have h_not_both_gt : ¬ (s₀ < sliceLen K θ t₁_lim ∧ s₀ < sliceLen K θ t₂_lim) := by
    intro ⟨hgt1, hgt2⟩
    have hc1 := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₁_lim) ht₁_gt_a (by linarith)).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    have hc2 := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₂_lim) (by linarith) ht₂_lt_b).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    -- For small `δ > 0`, `(t₁_lim - δ, t₂_lim + δ)` gives `s₀ + 2δ ∈ S_set`
    let ε := min (sliceLen K θ t₁_lim - s₀) (sliceLen K θ t₂_lim - s₀) / 2
    have hε : 0 < ε := by positivity
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hc1 ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hc2 ε hε
    let δ := min (min δ₁ δ₂ / 2) (min (t₁_lim - a) (b - t₂_lim) / 2)
    let δ' := min δ (ε / 2)
    have hδ' : 0 < δ' := lt_min (lt_min (by positivity)
      (div_pos (lt_min (by linarith) (by linarith)) (by norm_num))) (by positivity)
    have h_in_S : s₀ + 2 * δ' ∈ S_set := by
      refine ⟨by linarith, t₁_lim - δ', t₂_lim + δ', ?_, ?_, by linarith, ?_, ?_⟩
      · have h1 : δ' ≤ δ := min_le_left _ _
        have h2 : δ ≤ min (t₁_lim - a) (b - t₂_lim) / 2 := min_le_right _ _
        have h3 : min (t₁_lim - a) (b - t₂_lim) ≤ t₁_lim - a := min_le_left _ _
        linarith
      · have h1 : δ' ≤ δ := min_le_left _ _
        have h2 : δ ≤ min (t₁_lim - a) (b - t₂_lim) / 2 := min_le_right _ _
        have h3 : min (t₁_lim - a) (b - t₂_lim) ≤ b - t₂_lim := min_le_right _ _
        linarith
      · have hdist : dist (t₁_lim - δ') t₁_lim < δ₁ := by
          rw [Real.dist_eq, show t₁_lim - δ' - t₁_lim = -δ' by ring, abs_neg, abs_of_pos hδ']
          exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left δ₁ δ₂]))
        have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₁ hdist)
        have hle_eps : 2 * δ' ≤ ε := by linarith [min_le_right δ (ε / 2)]
        have hle_min : 2 * ε ≤ sliceLen K θ t₁_lim - s₀ := by
          dsimp only [ε]; linarith [min_le_left (sliceLen K θ t₁_lim - s₀) (sliceLen K θ t₂_lim - s₀)]
        linarith
      · have hdist : dist (t₂_lim + δ') t₂_lim < δ₂ := by
          rw [Real.dist_eq, show t₂_lim + δ' - t₂_lim = δ' by ring, abs_of_pos hδ']
          exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right δ₁ δ₂]))
        have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₂ hdist)
        have hle_eps : 2 * δ' ≤ ε := by linarith [min_le_right δ (ε / 2)]
        have hle_min : 2 * ε ≤ sliceLen K θ t₂_lim - s₀ := by
          dsimp only [ε]; linarith [min_le_right (sliceLen K θ t₁_lim - s₀) (sliceLen K θ t₂_lim - s₀)]
        linarith
    linarith [le_csSup hS_bdd h_in_S]
  have h_eq₁ : sliceLen K θ t₁_lim = s₀ := by
    by_contra hne
    have hgt1 : s₀ < sliceLen K θ t₁_lim := lt_of_le_of_ne h_len₁_ge (Ne.symm hne)
    -- Shift both `t₁_lim` and `t₂_lim` left by small `δ > 0`
    have hc1 := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₁_lim) ht₁_gt_a (by linarith)).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hc1 ((sliceLen K θ t₁_lim - s₀) / 2) (by linarith)
    let δ := min (δ₁ / 2) (min (t₁_lim - a) (s₀ / 2) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (div_pos (lt_min (by linarith) (by linarith)) (by norm_num))
    have hδ_le_s : δ ≤ s₀ / 4 := by
      have h1 : δ ≤ min (t₁_lim - a) (s₀ / 2) / 2 := min_le_right _ _
      have h2 : min (t₁_lim - a) (s₀ / 2) ≤ s₀ / 2 := min_le_right _ _
      linarith
    have h_mid := sliceLen_strict_between hK θ (t := t₂_lim - δ) ht₁_gt_a ht₂_lt_b (by linarith) (by linarith)
    have h_gt2 : s₀ < sliceLen K θ (t₂_lim - δ) :=
      lt_of_le_of_lt (le_min h_len₁_ge h_len₂_ge) h_mid
    have h_gt1 : s₀ < sliceLen K θ (t₁_lim - δ) := by
      have hdist : dist (t₁_lim - δ) t₁_lim < δ₁ := by
        rw [Real.dist_eq, show t₁_lim - δ - t₁_lim = -δ by ring, abs_neg, abs_of_pos hδ]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₁ hdist)
      linarith
    -- Now `t₁_lim - δ` and `t₂_lim - δ` both have `sliceLen > s₀` and difference `s₀`, same argument!
    have h_a_gt : 0 < (t₁_lim - δ) - a := by
      have h1 : δ ≤ min (t₁_lim - a) (s₀ / 2) / 2 := min_le_right _ _
      have h2 : min (t₁_lim - a) (s₀ / 2) ≤ t₁_lim - a := min_le_left _ _
      linarith
    have hc1' := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₁_lim - δ) (by dsimp; linarith) (by dsimp; linarith)).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    have hc2' := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₂_lim - δ) (by dsimp; linarith) (by dsimp; linarith)).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    let ε := min (sliceLen K θ (t₁_lim - δ) - s₀) (sliceLen K θ (t₂_lim - δ) - s₀) / 2
    have hε : 0 < ε := by positivity
    obtain ⟨δ₁', hδ₁', hb₁'⟩ := Metric.continuousAt_iff.mp hc1' ε hε
    obtain ⟨δ₂', hδ₂', hb₂'⟩ := Metric.continuousAt_iff.mp hc2' ε hε
    let δ' := min (min δ₁' δ₂' / 2) (min ((t₁_lim - δ) - a) (b - (t₂_lim - δ)) / 2)
    let δ'' := min δ' (ε / 2)
    have h_a_gt : 0 < (t₁_lim - δ) - a := by
      have h1 : δ ≤ min (t₁_lim - a) (s₀ / 2) / 2 := min_le_right _ _
      have h2 : min (t₁_lim - a) (s₀ / 2) ≤ t₁_lim - a := min_le_left _ _
      linarith
    have hδ'' : 0 < δ'' := lt_min (lt_min (by positivity)
      (div_pos (lt_min h_a_gt (by linarith)) (by norm_num))) (by positivity)
    have h_in_S : s₀ + 2 * δ'' ∈ S_set := by
      refine ⟨by linarith, (t₁_lim - δ) - δ'', (t₂_lim - δ) + δ'', ?_, ?_, by linarith, ?_, ?_⟩
      · have h1 : δ'' ≤ δ' := min_le_left _ _
        have h2 : δ' ≤ min ((t₁_lim - δ) - a) (b - (t₂_lim - δ)) / 2 := min_le_right _ _
        have h3 : min ((t₁_lim - δ) - a) (b - (t₂_lim - δ)) ≤ (t₁_lim - δ) - a := min_le_left _ _
        linarith
      · have h1 : δ'' ≤ δ' := min_le_left _ _
        have h2 : δ' ≤ min ((t₁_lim - δ) - a) (b - (t₂_lim - δ)) / 2 := min_le_right _ _
        have h3 : min ((t₁_lim - δ) - a) (b - (t₂_lim - δ)) ≤ b - (t₂_lim - δ) := min_le_right _ _
        linarith
      · have hdist : dist ((t₁_lim - δ) - δ'') (t₁_lim - δ) < δ₁' := by
          rw [Real.dist_eq, show (t₁_lim - δ) - δ'' - (t₁_lim - δ) = -δ'' by ring, abs_neg, abs_of_pos hδ'']
          exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left δ₁' δ₂']))
        have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₁' hdist)
        have hle_eps : 2 * δ'' ≤ ε := by linarith [min_le_right δ' (ε / 2)]
        have hle_min : 2 * ε ≤ sliceLen K θ (t₁_lim - δ) - s₀ := by
          dsimp only [ε]; linarith [min_le_left (sliceLen K θ (t₁_lim - δ) - s₀) (sliceLen K θ (t₂_lim - δ) - s₀)]
        linarith
      · have hdist : dist ((t₂_lim - δ) + δ'') (t₂_lim - δ) < δ₂' := by
          rw [Real.dist_eq, show (t₂_lim - δ) + δ'' - (t₂_lim - δ) = δ'' by ring, abs_of_pos hδ'']
          exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right δ₁' δ₂']))
        have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₂' hdist)
        have hle_eps : 2 * δ'' ≤ ε := by linarith [min_le_right δ' (ε / 2)]
        have hle_min : 2 * ε ≤ sliceLen K θ (t₂_lim - δ) - s₀ := by
          dsimp only [ε]; linarith [min_le_right (sliceLen K θ (t₁_lim - δ) - s₀) (sliceLen K θ (t₂_lim - δ) - s₀)]
        linarith
    linarith [le_csSup hS_bdd h_in_S]
  have h_eq₂ : sliceLen K θ t₂_lim = s₀ := by
    by_contra hne
    have hgt2 : s₀ < sliceLen K θ t₂_lim := lt_of_le_of_ne h_len₂_ge (Ne.symm hne)
    have hc2 := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₂_lim) (by linarith) ht₂_lt_b).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hc2 ((sliceLen K θ t₂_lim - s₀) / 2) (by linarith)
    let δ := min (δ₂ / 2) (min (b - t₂_lim) (s₀ / 2) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (div_pos (lt_min (by linarith) (by linarith)) (by norm_num))
    have h_δ_le : δ ≤ s₀ / 4 := by
      have h1 : δ ≤ min (b - t₂_lim) (s₀ / 2) / 2 := min_le_right _ _
      have h2 : min (b - t₂_lim) (s₀ / 2) ≤ s₀ / 2 := min_le_right _ _
      linarith
    have h_mid := sliceLen_strict_between hK θ (t := t₁_lim + δ) ht₁_gt_a ht₂_lt_b (by linarith) (by linarith)
    have h_gt1 : s₀ < sliceLen K θ (t₁_lim + δ) :=
      lt_of_le_of_lt (le_min h_len₁_ge h_len₂_ge) h_mid
    have h_gt2 : s₀ < sliceLen K θ (t₂_lim + δ) := by
      have hdist : dist (t₂_lim + δ) t₂_lim < δ₂ := by
        rw [Real.dist_eq, show t₂_lim + δ - t₂_lim = δ by ring, abs_of_pos hδ]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₂ hdist)
      linarith
    have h_b_gt : 0 < b - (t₂_lim + δ) := by
      have h1 : δ ≤ min (b - t₂_lim) (s₀ / 2) / 2 := min_le_right _ _
      have h2 : min (b - t₂_lim) (s₀ / 2) ≤ b - t₂_lim := min_le_left _ _
      linarith
    have hc1' := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₁_lim + δ) (by linarith) (by linarith)).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    have hc2' := (sliceLen_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t₂_lim + δ) (by linarith) (by linarith)).comp
      (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    let ε := min (sliceLen K θ (t₁_lim + δ) - s₀) (sliceLen K θ (t₂_lim + δ) - s₀) / 2
    have hε : 0 < ε := by positivity
    obtain ⟨δ₁', hδ₁', hb₁'⟩ := Metric.continuousAt_iff.mp hc1' ε hε
    obtain ⟨δ₂', hδ₂', hb₂'⟩ := Metric.continuousAt_iff.mp hc2' ε hε
    let δ' := min (min δ₁' δ₂' / 2) (min ((t₁_lim + δ) - a) (b - (t₂_lim + δ)) / 2)
    let δ'' := min δ' (ε / 2)
    have h_b_gt' : 0 < b - (t₂_lim + δ) := by
      have h1 : δ ≤ min (b - t₂_lim) (s₀ / 2) / 2 := min_le_right _ _
      have h2 : min (b - t₂_lim) (s₀ / 2) ≤ b - t₂_lim := min_le_left _ _
      linarith
    have hδ'' : 0 < δ'' := lt_min (lt_min (by positivity)
      (div_pos (lt_min (by linarith) h_b_gt') (by norm_num))) (by positivity)
    have h_in_S : s₀ + 2 * δ'' ∈ S_set := by
      refine ⟨by linarith, (t₁_lim + δ) - δ'', (t₂_lim + δ) + δ'', ?_, ?_, by linarith, ?_, ?_⟩
      · have h1 : δ'' ≤ δ' := min_le_left _ _
        have h2 : δ' ≤ min (t₁_lim + δ - a) (b - (t₂_lim + δ)) / 2 := min_le_right _ _
        have h3 : min (t₁_lim + δ - a) (b - (t₂_lim + δ)) ≤ t₁_lim + δ - a := min_le_left _ _
        linarith
      · have h1 : δ'' ≤ δ' := min_le_left _ _
        have h2 : δ' ≤ min (t₁_lim + δ - a) (b - (t₂_lim + δ)) / 2 := min_le_right _ _
        have h3 : min (t₁_lim + δ - a) (b - (t₂_lim + δ)) ≤ b - (t₂_lim + δ) := min_le_right _ _
        linarith
      · have hdist : dist ((t₁_lim + δ) - δ'') (t₁_lim + δ) < δ₁' := by
          rw [Real.dist_eq, show (t₁_lim + δ) - δ'' - (t₁_lim + δ) = -δ'' by ring, abs_neg, abs_of_pos hδ'']
          exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left δ₁' δ₂']))
        have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₁' hdist)
        have hle_eps : 2 * δ'' ≤ ε := by linarith [min_le_right δ' (ε / 2)]
        have hle_min : 2 * ε ≤ sliceLen K θ (t₁_lim + δ) - s₀ := by
          dsimp only [ε]; linarith [min_le_left (sliceLen K θ (t₁_lim + δ) - s₀) (sliceLen K θ (t₂_lim + δ) - s₀)]
        linarith
      · have hdist : dist ((t₂_lim + δ) + δ'') (t₂_lim + δ) < δ₂' := by
          rw [Real.dist_eq, show (t₂_lim + δ) + δ'' - (t₂_lim + δ) = δ'' by ring, abs_of_pos hδ'']
          exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right δ₁' δ₂']))
        have hlen := abs_lt.mp (by simpa [Real.dist_eq] using hb₂' hdist)
        have hle_eps : 2 * δ'' ≤ ε := by linarith [min_le_right δ' (ε / 2)]
        have hle_min : 2 * ε ≤ sliceLen K θ (t₂_lim + δ) - s₀ := by
          dsimp only [ε]; linarith [min_le_right (sliceLen K θ (t₁_lim + δ) - s₀) (sliceLen K θ (t₂_lim + δ) - s₀)]
        linarith
    linarith [le_csSup hS_bdd h_in_S]
  refine ⟨t₁_lim, s₀, hs₀_ge, ht₁_gt_a, by linarith, h_eq₁, by rw [show t₁_lim + s₀ = t₂_lim by linarith]; exact h_eq₂⟩

/-- Midpoint of the `θ`-slice of `K` at offset `t`. -/
noncomputable def sliceMid (K : Set (ℝ × ℝ)) (θ t : ℝ) : ℝ :=
  (sliceMin K θ t + sliceMax K θ t) / 2

lemma sliceMid_add_pi {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (θ t : ℝ) (hne : (sliceSet K θ t).Nonempty) :
    sliceMid K (θ + Real.pi) (-t) = -sliceMid K θ t := by
  unfold sliceMid
  have hcomp := sliceSet_isCompact hK_comp θ t
  have hne' : (sliceSet K (θ + Real.pi) (-t)).Nonempty :=
    ⟨-hne.some, (sliceSet_add_pi K θ t (-hne.some)).mpr (by simpa using hne.some_mem)⟩
  have hcomp' := sliceSet_isCompact hK_comp (θ + Real.pi) (-t)
  have hmin : sliceMin K (θ + Real.pi) (-t) = -sliceMax K θ t := by
    apply le_antisymm
    · have hmem : -sliceMax K θ t ∈ sliceSet K (θ + Real.pi) (-t) :=
        (sliceSet_add_pi K θ t (-sliceMax K θ t)).mpr (by rw [neg_neg]; exact hcomp.isClosed.csSup_mem hne hcomp.bddAbove)
      exact csInf_le hcomp'.bddBelow hmem
    · refine le_csInf hne' fun v hv => ?_
      have hv' : -v ∈ sliceSet K θ t := (sliceSet_add_pi K θ t v).mp hv
      have hle : -v ≤ sliceMax K θ t := le_csSup hcomp.bddAbove hv'
      linarith
  have hmax : sliceMax K (θ + Real.pi) (-t) = -sliceMin K θ t := by
    apply le_antisymm
    · refine csSup_le hne' fun v hv => ?_
      have hv' : -v ∈ sliceSet K θ t := (sliceSet_add_pi K θ t v).mp hv
      have hle : sliceMin K θ t ≤ -v := csInf_le hcomp.bddBelow hv'
      linarith
    · have hmem : -sliceMin K θ t ∈ sliceSet K (θ + Real.pi) (-t) :=
        (sliceSet_add_pi K θ t (-sliceMin K θ t)).mpr (by rw [neg_neg]; exact hcomp.isClosed.csInf_mem hne hcomp.bddBelow)
      exact le_csSup hcomp'.bddAbove hmem
  rw [hmin, hmax]; ring

lemma sliceMid_continuousAt {K : Set (ℝ × ℝ)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (0 : ℝ × ℝ) ∈ interior K) (p : ℝ × ℝ)
    (hp_a : -supportFun K (-dirU p.1) < p.2) (hp_b : p.2 < supportFun K (dirU p.1)) :
    ContinuousAt (fun q : ℝ × ℝ => sliceMid K q.1 q.2) p :=
  ((sliceMin_continuousAt hK_conv hK_comp hK_int p hp_a hp_b).add
    (sliceMax_continuousAt hK_conv hK_comp hK_int p hp_a hp_b)).div_const 2

lemma interior_dotP_lt_supportFun {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    {q u : ℝ × ℝ} (hq : q ∈ interior K) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    dotP q u < supportFun K u := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let ε := r / 2
  have hε : 0 < ε := by positivity
  let q' : ℝ × ℝ := (q.1 + ε * u.1, q.2 + ε * u.2)
  have hq'_mem : q' ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |u.1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩
    have h2 : |u.2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg u.1], by nlinarith [sq_nonneg u.1]⟩
    simp only [q', add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact max_lt (lt_of_le_of_lt (mul_le_of_le_one_right hε.le h1) (by dsimp only [ε]; linarith))
      (lt_of_le_of_lt (mul_le_of_le_one_right hε.le h2) (by dsimp only [ε]; linarith))
  have hle := dotP_le_supportFun hK_comp hq'_mem (u := u)
  have hdot : dotP q' u = dotP q u + ε := by
    dsimp only [dotP, q']; linear_combination ε * hu
  linarith

/-- For a strictly convex body `K` and any orientation `θ`, there exists an inscribed
rhombus with diagonals parallel to `dirU θ` and `dirV θ`, i.e. a center `(t₀, v₀)`
with `v₀ = sliceMid K θ t₀` and `t₀ = -sliceMid K (θ + π/2) v₀`. -/
lemma exists_inscribed_rhombus {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : ℝ × ℝ) r₀ ⊆ K) (θ : ℝ) :
    ∃ t₀ v₀ : ℝ,
      -supportFun K (-dirU θ) < t₀ ∧ t₀ < supportFun K (dirU θ) ∧
      -supportFun K (-dirU (θ + Real.pi / 2)) < v₀ ∧ v₀ < supportFun K (dirU (θ + Real.pi / 2)) ∧
      v₀ = sliceMid K θ t₀ ∧ t₀ = -sliceMid K (θ + Real.pi / 2) v₀ := by
  let a := -supportFun K (-dirU θ)
  let b := supportFun K (dirU θ)
  let a' := -supportFun K (-dirU (θ + Real.pi / 2))
  let b' := supportFun K (dirU (θ + Real.pi / 2))
  have ha_le : a ≤ -r₀ := by
    have hmem : (-r₀ * (dirU θ).1, -r₀ * (dirU θ).2) ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
        sub_zero, sub_zero, abs_mul, abs_mul, abs_neg, abs_of_pos hr₀]
      have hu1 : |(dirU θ).1| ≤ 1 := by simp only [dirU]; exact Real.abs_cos_le_one θ
      have hu2 : |(dirU θ).2| ≤ 1 := by simp only [dirU]; exact Real.abs_sin_le_one θ
      exact max_le (mul_le_of_le_one_right hr₀.le hu1) (mul_le_of_le_one_right hr₀.le hu2)
    have hle := dotP_le_supportFun hK.2.1 hmem (u := -dirU θ)
    have hdot : dotP (-r₀ * (dirU θ).1, -r₀ * (dirU θ).2) (-dirU θ) = r₀ := by
      have hu := dirU_sq θ; dsimp only [dotP] at hu ⊢; simp only [Prod.fst_neg, Prod.snd_neg]
      linear_combination r₀ * hu
    dsimp only [a]; linarith
  have hb_ge : r₀ ≤ b := by
    have hmem : (r₀ * (dirU θ).1, r₀ * (dirU θ).2) ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
        sub_zero, sub_zero, abs_mul, abs_mul, abs_of_pos hr₀]
      have hu1 : |(dirU θ).1| ≤ 1 := by simp only [dirU]; exact Real.abs_cos_le_one θ
      have hu2 : |(dirU θ).2| ≤ 1 := by simp only [dirU]; exact Real.abs_sin_le_one θ
      exact max_le (mul_le_of_le_one_right hr₀.le hu1) (mul_le_of_le_one_right hr₀.le hu2)
    have hle := dotP_le_supportFun hK.2.1 hmem (u := dirU θ)
    have hdot : dotP (r₀ * (dirU θ).1, r₀ * (dirU θ).2) (dirU θ) = r₀ := by
      have hu := dirU_sq θ; dsimp only [dotP] at hu ⊢; linear_combination r₀ * hu
    dsimp only [b]; linarith
  have hv_mem : ∀ t, a < t → t < b → a' < sliceMid K θ t ∧ sliceMid K θ t < b' := by
    intro t hta htb
    have hlt := sliceMin_lt_sliceMax hK.1 hK.2.1 hK.2.2.1 θ t hta htb
    have hp_int : (t * (dirU θ).1 + sliceMid K θ t * (dirV θ).1,
        t * (dirU θ).2 + sliceMid K θ t * (dirV θ).2) ∈ interior K := by
      apply slice_strict_mem_interior hK.1 hK.2.1 hK.2.2.1 θ t (sliceMid K θ t) hta htb
      · dsimp only [sliceMid]; linarith
      · dsimp only [sliceMid]; linarith
    have hdot : dotP (t * (dirU θ).1 + sliceMid K θ t * (dirV θ).1,
        t * (dirU θ).2 + sliceMid K θ t * (dirV θ).2) (dirU (θ + Real.pi / 2)) = sliceMid K θ t := by
      have h1 : dirU (θ + Real.pi / 2) = dirV θ := by
        ext <;> simp [dirU, dirV, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      rw [h1, dotP_coord_v]
    have h1 := interior_dotP_lt_supportFun hK.2.1 hp_int (u := dirU (θ + Real.pi / 2)) (by
      have := dirU_sq (θ + Real.pi / 2); dsimp only [dotP] at this; linarith)
    have h2 := interior_dotP_lt_supportFun hK.2.1 hp_int (u := -dirU (θ + Real.pi / 2)) (by
      have := dirU_sq (θ + Real.pi / 2); dsimp only [dotP] at this; simp only [Prod.fst_neg, Prod.snd_neg]; linarith)
    have hdot2 : dotP (t * (dirU θ).1 + sliceMid K θ t * (dirV θ).1,
        t * (dirU θ).2 + sliceMid K θ t * (dirV θ).2) (-dirU (θ + Real.pi / 2)) = -sliceMid K θ t := by
      have h1 : dirU (θ + Real.pi / 2) = dirV θ := by
        ext <;> simp [dirU, dirV, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      rw [h1]; dsimp only [dotP]; simp only [Prod.fst_neg, Prod.snd_neg]
      have := dotP_coord_v θ t (sliceMid K θ t); dsimp only [dotP] at this; linarith
    dsimp only [a', b']; constructor <;> linarith
  let g : ℝ → ℝ := fun t => t + sliceMid K (θ + Real.pi / 2) (sliceMid K θ t)
  have hg_cont : ContinuousOn g (Set.Ioo a b) := by
    intro t ht
    have h1 : ContinuousAt (fun x => sliceMid K θ x) t :=
      (sliceMid_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ, t) ht.1 ht.2).comp
        (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    have h2 : ContinuousAt (fun v => sliceMid K (θ + Real.pi / 2) v) (sliceMid K θ t) :=
      (sliceMid_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ + Real.pi / 2, sliceMid K θ t)
        (hv_mem t ht.1 ht.2).1 (hv_mem t ht.1 ht.2).2).comp
        (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
    exact (continuousAt_id.add (h2.comp h1)).continuousWithinAt
  have h_le_zero : ∃ t₁ ∈ Set.Ioo a b, g t₁ ≤ 0 := by
    by_contra h_pos
    push Not at h_pos
    have hab : a < b := by linarith
    let tseq : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 2)
    have htseq_mem : ∀ n, tseq n ∈ Set.Ioo a b := fun n => by
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : (0 : ℝ) < (b - a) / ((n : ℝ) + 2) := div_pos (by linarith) hden
      have h2 : (b - a) / ((n : ℝ) + 2) < b - a :=
        div_lt_self (by linarith) (by linarith)
      exact ⟨by dsimp only [tseq]; linarith, by dsimp only [tseq]; linarith⟩
    have htseq_tend : Filter.Tendsto tseq Filter.atTop (nhds a) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [tseq] using tendsto_const_nhds.add h0
    let pseq : ℕ → ℝ × ℝ := fun n =>
      (tseq n * (dirU θ).1 + sliceMid K θ (tseq n) * (dirV θ).1,
       tseq n * (dirU θ).2 + sliceMid K θ (tseq n) * (dirV θ).2)
    have hpseq_mem : ∀ n, pseq n ∈ K := fun n => by
      have hlt := sliceMin_lt_sliceMax hK.1 hK.2.1 hK.2.2.1 θ (tseq n) (htseq_mem n).1 (htseq_mem n).2
      exact interior_subset <| slice_strict_mem_interior hK.1 hK.2.1 hK.2.2.1 θ (tseq n)
        (sliceMid K θ (tseq n)) (htseq_mem n).1 (htseq_mem n).2
        (by dsimp only [sliceMid]; linarith) (by dsimp only [sliceMid]; linarith)
    obtain ⟨p_a, hp_a_mem, φ, hφ_strict, hp_tend⟩ := hK.2.1.tendsto_subseq hpseq_mem
    have h_dot_u : dotP p_a (dirU θ) = a := by
      have h_eq : ∀ n, dotP (pseq (φ n)) (dirU θ) = tseq (φ n) := fun n => dotP_coord_u θ (tseq (φ n)) _
      have h_tend1 : Filter.Tendsto (fun n => dotP (pseq (φ n)) (dirU θ)) Filter.atTop (nhds (dotP p_a (dirU θ))) := by
        unfold dotP dirU
        exact (((continuous_fst.tendsto _).comp hp_tend).mul tendsto_const_nhds).add
          (((continuous_snd.tendsto _).comp hp_tend).mul tendsto_const_nhds)
      have h_tend2 : Filter.Tendsto (fun n => tseq (φ n)) Filter.atTop (nhds a) :=
        htseq_tend.comp hφ_strict.tendsto_atTop
      exact tendsto_nhds_unique (by simpa [h_eq] using h_tend1) h_tend2
    let v_a := dotP p_a (dirV θ)
    have hv_a_tend : Filter.Tendsto (fun n => sliceMid K θ (tseq (φ n))) Filter.atTop (nhds v_a) := by
      have h_eq : ∀ n, dotP (pseq (φ n)) (dirV θ) = sliceMid K θ (tseq (φ n)) := fun n => dotP_coord_v θ (tseq (φ n)) _
      have h_tend1 : Filter.Tendsto (fun n => dotP (pseq (φ n)) (dirV θ)) Filter.atTop (nhds v_a) := by
        unfold v_a dotP dirV
        exact (((continuous_fst.tendsto _).comp hp_tend).mul tendsto_const_nhds).add
          (((continuous_snd.tendsto _).comp hp_tend).mul tendsto_const_nhds)
      simpa [h_eq] using h_tend1
    -- If `a' < v_a < b'`, then `g (tseq (φ n)) → a + sliceMid K (θ + π/2) v_a < 0`, contradiction.
    by_cases hva : a' < v_a ∧ v_a < b'
    · have hcont_v : ContinuousAt (fun v => sliceMid K (θ + Real.pi / 2) v) v_a :=
        (sliceMid_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ + Real.pi / 2, v_a) hva.1 hva.2).comp
          (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
      have h_tend_g : Filter.Tendsto (fun n => g (tseq (φ n))) Filter.atTop
          (nhds (a + sliceMid K (θ + Real.pi / 2) v_a)) :=
        (htseq_tend.comp hφ_strict.tendsto_atTop).add (hcont_v.tendsto.comp hv_a_tend)
      have h_lt_zero : a + sliceMid K (θ + Real.pi / 2) v_a < 0 := by
        have hlt' := sliceMin_lt_sliceMax hK.1 hK.2.1 hK.2.2.1 (θ + Real.pi / 2) v_a hva.1 hva.2
        have hp'_int : (v_a * (dirU (θ + Real.pi / 2)).1 + sliceMid K (θ + Real.pi / 2) v_a * (dirV (θ + Real.pi / 2)).1,
            v_a * (dirU (θ + Real.pi / 2)).2 + sliceMid K (θ + Real.pi / 2) v_a * (dirV (θ + Real.pi / 2)).2) ∈ interior K :=
          slice_strict_mem_interior hK.1 hK.2.1 hK.2.2.1 (θ + Real.pi / 2) v_a
            (sliceMid K (θ + Real.pi / 2) v_a) hva.1 hva.2 (by dsimp only [sliceMid]; linarith) (by dsimp only [sliceMid]; linarith)
        have hdot' : dotP (v_a * (dirU (θ + Real.pi / 2)).1 + sliceMid K (θ + Real.pi / 2) v_a * (dirV (θ + Real.pi / 2)).1,
            v_a * (dirU (θ + Real.pi / 2)).2 + sliceMid K (θ + Real.pi / 2) v_a * (dirV (θ + Real.pi / 2)).2) (-dirU θ) =
            sliceMid K (θ + Real.pi / 2) v_a := by
          have hv_eq : dirV (θ + Real.pi / 2) = -dirU θ := by
            ext <;> simp [dirU, dirV, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
          rw [← hv_eq, dotP_coord_v]
        have hlt_a := interior_dotP_lt_supportFun hK.2.1 hp'_int (u := -dirU θ) (by
          have := dirU_sq θ; dsimp only [dotP] at this; simp only [Prod.fst_neg, Prod.snd_neg]; linarith)
        dsimp only [a]; linarith
      have h_ge_zero : 0 ≤ a + sliceMid K (θ + Real.pi / 2) v_a :=
        ge_of_tendsto h_tend_g (Filter.Eventually.of_forall fun n => le_of_lt (h_pos (tseq (φ n)) (htseq_mem (φ n))))
      linarith
    · sorry
  have h_ge_zero : ∃ t₂ ∈ Set.Ioo a b, 0 ≤ g t₂ := by
    by_contra h_neg
    push Not at h_neg
    have hab : a < b := by linarith
    let tseq : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 2)
    have htseq_mem : ∀ n, tseq n ∈ Set.Ioo a b := fun n => by
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : (0 : ℝ) < (b - a) / ((n : ℝ) + 2) := div_pos (by linarith) hden
      have h2 : (b - a) / ((n : ℝ) + 2) < b - a :=
        div_lt_self (by linarith) (by linarith)
      exact ⟨by dsimp only [tseq]; linarith, by dsimp only [tseq]; linarith⟩
    have htseq_tend : Filter.Tendsto tseq Filter.atTop (nhds b) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [tseq] using tendsto_const_nhds.sub h0
    let pseq : ℕ → ℝ × ℝ := fun n =>
      (tseq n * (dirU θ).1 + sliceMid K θ (tseq n) * (dirV θ).1,
       tseq n * (dirU θ).2 + sliceMid K θ (tseq n) * (dirV θ).2)
    have hpseq_mem : ∀ n, pseq n ∈ K := fun n => by
      have hlt := sliceMin_lt_sliceMax hK.1 hK.2.1 hK.2.2.1 θ (tseq n) (htseq_mem n).1 (htseq_mem n).2
      exact interior_subset <| slice_strict_mem_interior hK.1 hK.2.1 hK.2.2.1 θ (tseq n)
        (sliceMid K θ (tseq n)) (htseq_mem n).1 (htseq_mem n).2
        (by dsimp only [sliceMid]; linarith) (by dsimp only [sliceMid]; linarith)
    obtain ⟨p_b, hp_b_mem, φ, hφ_strict, hp_tend⟩ := hK.2.1.tendsto_subseq hpseq_mem
    let v_b := dotP p_b (dirV θ)
    have hv_b_tend : Filter.Tendsto (fun n => sliceMid K θ (tseq (φ n))) Filter.atTop (nhds v_b) := by
      have h_eq : ∀ n, dotP (pseq (φ n)) (dirV θ) = sliceMid K θ (tseq (φ n)) := fun n => dotP_coord_v θ (tseq (φ n)) _
      have h_tend1 : Filter.Tendsto (fun n => dotP (pseq (φ n)) (dirV θ)) Filter.atTop (nhds v_b) := by
        unfold v_b dotP dirV
        exact (((continuous_fst.tendsto _).comp hp_tend).mul tendsto_const_nhds).add
          (((continuous_snd.tendsto _).comp hp_tend).mul tendsto_const_nhds)
      simpa [h_eq] using h_tend1
    by_cases hvb : a' < v_b ∧ v_b < b'
    · have hcont_v : ContinuousAt (fun v => sliceMid K (θ + Real.pi / 2) v) v_b :=
        (sliceMid_continuousAt hK.1 hK.2.1 hK.2.2.1 (θ + Real.pi / 2, v_b) hvb.1 hvb.2).comp
          (Continuous.prodMk continuous_const continuous_id |>.continuousAt)
      have h_tend_g : Filter.Tendsto (fun n => g (tseq (φ n))) Filter.atTop
          (nhds (b + sliceMid K (θ + Real.pi / 2) v_b)) :=
        (htseq_tend.comp hφ_strict.tendsto_atTop).add (hcont_v.tendsto.comp hv_b_tend)
      have h_gt_zero : 0 < b + sliceMid K (θ + Real.pi / 2) v_b := by
        have hlt' := sliceMin_lt_sliceMax hK.1 hK.2.1 hK.2.2.1 (θ + Real.pi / 2) v_b hvb.1 hvb.2
        have hp'_int : (v_b * (dirU (θ + Real.pi / 2)).1 + sliceMid K (θ + Real.pi / 2) v_b * (dirV (θ + Real.pi / 2)).1,
            v_b * (dirU (θ + Real.pi / 2)).2 + sliceMid K (θ + Real.pi / 2) v_b * (dirV (θ + Real.pi / 2)).2) ∈ interior K :=
          slice_strict_mem_interior hK.1 hK.2.1 hK.2.2.1 (θ + Real.pi / 2) v_b
            (sliceMid K (θ + Real.pi / 2) v_b) hvb.1 hvb.2 (by dsimp only [sliceMid]; linarith) (by dsimp only [sliceMid]; linarith)
        have hdot' : dotP (v_b * (dirU (θ + Real.pi / 2)).1 + sliceMid K (θ + Real.pi / 2) v_b * (dirV (θ + Real.pi / 2)).1,
            v_b * (dirU (θ + Real.pi / 2)).2 + sliceMid K (θ + Real.pi / 2) v_b * (dirV (θ + Real.pi / 2)).2) (dirU θ) =
            -sliceMid K (θ + Real.pi / 2) v_b := by
          have hv_eq : dirV (θ + Real.pi / 2) = -dirU θ := by
            ext <;> simp [dirU, dirV, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
          rw [← neg_neg (dirU θ), ← hv_eq]
          have := dotP_coord_v (θ + Real.pi / 2) v_b (sliceMid K (θ + Real.pi / 2) v_b)
          dsimp only [dotP] at this ⊢; simp only [Prod.fst_neg, Prod.snd_neg]; linarith
        have hlt_b := interior_dotP_lt_supportFun hK.2.1 hp'_int (u := dirU θ) (by
          have := dirU_sq θ; dsimp only [dotP] at this; linarith)
        dsimp only [b]; linarith
      have h_le_zero' : b + sliceMid K (θ + Real.pi / 2) v_b ≤ 0 :=
        le_of_tendsto h_tend_g (Filter.Eventually.of_forall fun n => le_of_lt (h_neg (tseq (φ n)) (htseq_mem (φ n))))
      linarith
    · sorry
  obtain ⟨t₁, ht₁_mem, ht₁_le⟩ := h_le_zero
  obtain ⟨t₂, ht₂_mem, ht₂_ge⟩ := h_ge_zero
  have h_iv : ∃ t₀ ∈ Set.Icc (min t₁ t₂) (max t₁ t₂), g t₀ = 0 := by
    by_cases h12 : t₁ ≤ t₂
    · rw [min_eq_left h12, max_eq_right h12]
      exact intermediate_value_Icc h12 (hg_cont.mono (Set.Icc_subset_Ioo_iff h12 |>.mpr ⟨ht₁_mem.1, ht₂_mem.2⟩)) ⟨ht₁_le, ht₂_ge⟩
    · push Not at h12
      rw [min_eq_right h12.le, max_eq_left h12.le]
      exact intermediate_value_Icc' h12.le (hg_cont.mono (Set.Icc_subset_Ioo_iff h12.le |>.mpr ⟨ht₂_mem.1, ht₁_mem.2⟩)) ⟨ht₁_le, ht₂_ge⟩
  obtain ⟨t₀, ht₀_mem, hg_eq⟩ := h_iv
  have ht₀_a : a < t₀ := lt_of_lt_of_le (lt_min ht₁_mem.1 ht₂_mem.1) ht₀_mem.1
  have ht₀_b : t₀ < b := lt_of_le_of_lt ht₀_mem.2 (max_lt ht₁_mem.2 ht₂_mem.2)
  exact ⟨t₀, sliceMid K θ t₀, ht₀_a, ht₀_b, (hv_mem t₀ ht₀_a ht₀_b).1, (hv_mem t₀ ht₀_a ht₀_b).2, rfl, by linarith⟩

/-- Emch (1913), Theorem V: a strictly convex body `K` has at most one inscribed
rhombus with diagonals parallel to `dirU θ` and `dirV θ`. -/
lemma unique_inscribed_rhombus {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K) (θ : ℝ)
    {t₀ v₀ t₁ v₁ : ℝ}
    (ht₀a : -supportFun K (-dirU θ) < t₀) (ht₀b : t₀ < supportFun K (dirU θ))
    (hv₀a : -supportFun K (-dirU (θ + Real.pi / 2)) < v₀) (hv₀b : v₀ < supportFun K (dirU (θ + Real.pi / 2)))
    (hm₀₁ : v₀ = sliceMid K θ t₀) (hm₀₂ : t₀ = -sliceMid K (θ + Real.pi / 2) v₀)
    (ht₁a : -supportFun K (-dirU θ) < t₁) (ht₁b : t₁ < supportFun K (dirU θ))
    (hv₁a : -supportFun K (-dirU (θ + Real.pi / 2)) < v₁) (hv₁b : v₁ < supportFun K (dirU (θ + Real.pi / 2)))
    (hm₁₁ : v₁ = sliceMid K θ t₁) (hm₁₂ : t₁ = -sliceMid K (θ + Real.pi / 2) v₁) :
    t₀ = t₁ ∧ v₀ = v₁ := by
  sorry

/-- For a strictly convex body `K` containing `closedBall 0 r₀` (`r₀ > 0`), there is an
inscribed square on `frontier K` of side length `≥ r₀ / 2`. -/
lemma emch_strictly_convex {K : Set (ℝ × ℝ)} (hK : StrictlyConvexBody K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : ℝ × ℝ) r₀ ⊆ K) :
    ∃ p₁ p₂ p₃ p₄, p₁ ∈ frontier K ∧ p₂ ∈ frontier K ∧ p₃ ∈ frontier K ∧ p₄ ∈ frontier K ∧
      IsSquare p₁ p₂ p₃ p₄ ∧
      r₀ / 2 ≤ Real.sqrt ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) := by
  sorry

end PostMillenniumProblems.Geometry
