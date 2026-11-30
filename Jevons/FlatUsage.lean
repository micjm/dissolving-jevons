import Jevons.TheoremB

/-! # Flat usage as the worst case in cumulative-usage learning

Stocks and usage are normalized at launch. The comparison uses penetration
as the matching coordinate. Each frozen-price denominator is evaluated at
the calendar time of its *own* learning trajectory.
-/

namespace Jevons.FlatUsage

open Real Set

/-- The transformed stock of the flat-usage benchmark at adoption share `s`. -/
noncomputable def flatState (c seed s : ℝ) : ℝ :=
  1 + c * (log (1 - seed) - log (1 - s))

private theorem grows {f : ℝ → ℝ} {T : ℝ}
    (h : ∀ t ∈ Icc 0 T, ∃ d ≥ 0, HasDerivAt f d t) :
    MonotoneOn f (Icc 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro t ht
    obtain ⟨_, _, hd⟩ := h t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, _, hd⟩ := h t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, hpos, hd⟩ := h t (interior_subset ht)
    rwa [hd.deriv]

/-- A normalized Model U trajectory. `v` is usage per adopter in launch units.
No constant elasticity or derivative is required of `v`. -/
structure Path (b e q seed Q₀ : ℝ) (x Q v : ℝ → ℝ) : Prop where
  adoption : ∀ t ≥ 0, HasDerivAt x
    (q * x t * (1 - x t) * exp (e * (b * log (Q t / Q₀)))) t
  experience : ∀ t ≥ 0, HasDerivAt Q (x t * v t) t
  share : ∀ t ≥ 0, 0 < x t ∧ x t < 1
  stock : ∀ t ≥ 0, 0 < Q t
  start : x 0 = seed
  initialStock : Q 0 = Q₀
  initialUsage : v 0 = 1
  usage : MonotoneOn v (Ici 0)

private theorem Path.share_mono {b e q seed Q₀ : ℝ} {x Q v : ℝ → ℝ}
    (p : Path b e q seed Q₀ x Q v) (hq : 0 < q) {T : ℝ} :
    MonotoneOn x (Icc 0 T) := by
  apply grows
  intro t ht
  refine ⟨_, ?_, p.adoption t ht.1⟩
  exact (mul_pos (mul_pos (mul_pos hq (p.share t ht.1).1)
    (sub_pos.mpr (p.share t ht.1).2)) (exp_pos _)).le

private theorem Path.one_le_usage {b e q seed Q₀ : ℝ} {x Q v : ℝ → ℝ}
    (p : Path b e q seed Q₀ x Q v) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ v t := by
  rw [← p.initialUsage]
  exact p.usage (show (0:ℝ) ∈ Ici 0 from (le_refl (0:ℝ))) ht ht

/-- Exact differential identities for the comparison: the transformed actual
stock grows at the flat-state derivative multiplied by usage at that date. -/
private theorem Path.state_derivatives {b e q seed Q₀ : ℝ} {x Q v : ℝ → ℝ}
    (p : Path b e q seed Q₀ x Q v) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    let k := 1 + b * e
    let c := k / (q * Q₀)
    let d := k / Q₀ * x t * exp (e * (b * log (Q t / Q₀)))
    HasDerivAt (fun s => flatState c seed (x s)) d t ∧
    HasDerivAt (fun s => exp (k * log (Q s / Q₀))) (d * v t) t := by
  dsimp only
  have hQ₀ : 0 < Q₀ := p.initialStock ▸ p.stock 0 le_rfl
  have hx := p.adoption t ht
  have hQ := p.experience t ht
  have hs := sub_pos.mpr (p.share t ht).2
  have hz := div_pos (p.stock t ht) hQ₀
  constructor
  · unfold flatState
    have hd := (((hx.const_sub 1).log hs.ne').const_sub (log (1 - seed))).const_mul
      ((1 + b * e) / (q * Q₀))
    convert hd.const_add 1 using 1
    dsimp
    field_simp [hs.ne', hq.ne', hQ₀.ne']
  · have hd := (((hQ.div_const Q₀).log hz.ne').const_mul (1 + b * e)).exp
    convert hd using 1
    dsimp
    rw [show (1 + b * e) * log (Q t / Q₀) =
        log (Q t / Q₀) + e * (b * log (Q t / Q₀)) by ring, exp_add, exp_log hz]
    field_simp [hQ₀.ne', (p.stock t ht).ne']

/-- Bounds on the accumulated learning stock at the same penetration; the
upper bound uses monotonicity up to the endpoint, without differentiating usage. -/
theorem Path.stock_sandwich {b e q seed Q₀ : ℝ} {x Q v : ℝ → ℝ}
    (p : Path b e q seed Q₀ x Q v) (hb : 0 < b) (he : 0 < e) (hq : 0 < q)
    {T : ℝ} (hT : 0 ≤ T) :
    let k := 1 + b * e
    let B := flatState (k / (q * Q₀)) seed (x T)
    let D := exp (k * log (Q T / Q₀))
    B ≤ D ∧ D ≤ v T * B := by
  let k := 1 + b * e
  let B := fun t => flatState (k / (q * Q₀)) seed (x t)
  let D := fun t => exp (k * log (Q t / Q₀))
  change B T ≤ D T ∧ D T ≤ v T * B T
  have hQ₀ : 0 < Q₀ := p.initialStock ▸ p.stock 0 le_rfl
  have hB0 : B 0 = 1 := by simp [B, flatState, p.start]
  have hD0 : D 0 = 1 := by simp [D, p.initialStock, hQ₀.ne']
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ d ≥ 0, HasDerivAt B d t ∧ HasDerivAt D (d * v t) t := by
    refine ⟨_, ?_, p.state_derivatives hq ht.1⟩
    exact (mul_pos (mul_pos (div_pos (by positivity) hQ₀) (p.share t ht.1).1) (exp_pos _)).le
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h1 : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  constructor
  · have hm : MonotoneOn (fun t => D t - B t) (Icc 0 T) := by
      apply grows
      intro t ht
      obtain ⟨d, hd, hB, hD⟩ := hdiff t ht
      exact ⟨_, by nlinarith [mul_nonneg hd (sub_nonneg.mpr (p.one_le_usage ht.1))], hD.sub hB⟩
    have := hm h0 h1 hT
    dsimp only at this
    linarith
  · have hm : MonotoneOn (fun t => v T * B t - D t) (Icc 0 T) := by
      apply grows
      intro t ht
      obtain ⟨d, hd, hB, hD⟩ := hdiff t ht
      exact ⟨_, by nlinarith [mul_nonneg hd (sub_nonneg.mpr (p.usage ht.1 hT ht.2))],
        (hB.const_mul (v T)).sub hD⟩
    have h := hm h0 h1 hT
    dsimp only at h
    rw [hB0, hD0, mul_one] at h
    linarith [p.one_le_usage hT]


private theorem flatState_one_le {c seed s : ℝ} (hc : 0 ≤ c) (hs : seed ≤ s)
    (h1 : s < 1) : 1 ≤ flatState c seed s := by
  have h := log_le_log (sub_pos.mpr h1) (show 1 - s ≤ 1 - seed by linarith)
  exact le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr h))

/-- A primitive for the passage time of the flat trajectory, valid on the
whole comparison interval. Clipping only extends the integrand outside it. -/
private theorem clock_exists {q c seed target r : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (hs : 0 < seed) (hle : seed ≤ target) (h1 : target < 1) :
    ∃ F : ℝ → ℝ, ∀ s ∈ Icc seed target, HasDerivAt F
      (1 / (q * s * (1 - s) * exp (r * log (flatState c seed s)))) s := by
  let clip := fun z : ℝ => min (max seed z) target
  have hlo (z) : seed ≤ clip z := le_min (le_max_left _ _) hle
  have hhi (z) : clip z ≤ target := min_le_right _ _
  have hsmall (z) := (hhi z).trans_lt h1
  have hclip : Continuous clip := by dsimp [clip]; fun_prop
  have hB : Continuous (fun z => flatState c seed (clip z)) := by
    unfold flatState
    have hl := (continuous_const.sub hclip).log (fun z => (sub_pos.mpr (hsmall z)).ne')
    fun_prop
  have hBpos (z) : 0 < flatState c seed (clip z) :=
    zero_lt_one.trans_le (flatState_one_le hc (hlo z) (hsmall z))
  let f := fun z => 1 / (q * clip z * (1 - clip z) * exp (r * log (flatState c seed (clip z))))
  have hf : Continuous f := by
    have hlog := hB.log (fun z => (hBpos z).ne')
    apply continuous_const.div
    · fun_prop
    · intro z
      exact (mul_pos (mul_pos (mul_pos hq (hs.trans_le (hlo z)))
        (sub_pos.mpr (hsmall z))) (exp_pos _)).ne'
  refine ⟨fun s => ∫ w in seed..s, f w, ?_⟩
  intro s h
  simpa [f, clip, max_eq_right h.1, min_eq_left h.2] using
    (hf.integral_hasStrictDerivAt seed s).hasDerivAt

/-- A path covers each adoption share at least as fast as the flat clock.
For the constant-one usage path the passage-time identity is exact. -/
private theorem Path.clock_bounds {b e q seed Q₀ T : ℝ} {x Q v F : ℝ → ℝ}
    (p : Path b e q seed Q₀ x Q v) (hb : 0 < b) (he : 0 < e) (hq : 0 < q)
    (hT : 0 ≤ T)
    (hF : ∀ s ∈ Icc seed (x T), HasDerivAt F (1 / (q * s * (1 - s) *
      exp (b * e / (1 + b * e) * log (flatState ((1 + b * e) / (q * Q₀)) seed s)))) s) :
    T ≤ F (x T) - F seed ∧ ((∀ t, v t = 1) → T = F (x T) - F seed) := by
  have hQ₀ : 0 < Q₀ := p.initialStock ▸ p.stock 0 le_rfl
  have hk : 0 < 1 + b * e := by positivity
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h1 : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  let G := fun t => F (x t) - t
  have hd (t) (ht : t ∈ Icc 0 T) :
      ∃ d, HasDerivAt G d t ∧ 0 ≤ d ∧ (v t = 1 → d = 0) := by
    have hm := p.share_mono hq (T := T)
    have hs : seed ≤ x t := p.start ▸ hm h0 ht ht.1
    have hf := (hF _ ⟨hs, hm ht h1 ht.2⟩).comp t (p.adoption t ht.1)
    have hBD := p.stock_sandwich hb he hq ht.1
    let B := flatState ((1 + b * e) / (q * Q₀)) seed (x t)
    let z := log (Q t / Q₀)
    change B ≤ exp ((1 + b * e) * z) ∧ exp ((1 + b * e) * z) ≤ v t * B at hBD
    have hB : 0 < B := zero_lt_one.trans_le (flatState_one_le (by positivity) hs (p.share t ht.1).2)
    have hlog := log_le_log hB hBD.1
    rw [log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ b * e / (1+b*e) by positivity)
    have halg : b * e / (1+b*e) * ((1+b*e)*z) = e*(b*z) := by field_simp
    rw [halg] at hmul
    let a := exp (b * e / (1+b*e) * log B)
    let m := exp (e*(b*z))
    have ham : a ≤ m := exp_le_exp.mpr hmul
    have ha : 0 < a := exp_pos _
    have hcancel : q * x t * (1 - x t) ≠ 0 :=
      (mul_pos (mul_pos hq (p.share t ht.1).1) (sub_pos.mpr (p.share t ht.1).2)).ne'
    refine ⟨m/a - 1, ?_, sub_nonneg.mpr ((one_le_div ha).mpr ham), ?_⟩
    · convert hf.sub (hasDerivAt_id t) using 1
      change m/a - 1 = 1 / ((q * x t * (1 - x t)) * a) * ((q * x t * (1 - x t)) * m) - 1
      generalize q * x t * (1 - x t) = w at hcancel ⊢
      field_simp [hcancel, ha.ne']
    · intro hv
      have hEq : B = exp ((1 + b * e) * z) :=
        le_antisymm hBD.1 (by simpa [hv] using hBD.2)
      have haeq : a = m := by simp [a, m, hEq, halg]
      simp [haeq, m, exp_ne_zero]
  have hl := grows (f := G) (T := T) (by
    intro t ht
    obtain ⟨d, hder, hpos, _⟩ := hd t ht
    exact ⟨d, hpos, hder⟩) h0 h1 hT
  dsimp [G] at hl
  rw [p.start] at hl
  refine ⟨by linarith, ?_⟩
  intro hv
  have h := grows (f := fun t => -G t) (T := T) (by
    intro t ht
    obtain ⟨d, hder, _, heq⟩ := hd t ht
    exact ⟨-d, by rw [heq (hv t)]; norm_num, hder.neg⟩) h0 h1 hT
  dsimp [G] at h
  rw [p.start] at h
  linarith

/-- At matched penetration neither an earlier frozen-price denominator nor
the actual per-adopter bill can make the ratio worse than under flat use. -/
theorem compare_at_share {b e q seed Q₀ t T : ℝ} {x Q v X S y : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (he : 0 < e) (hq : 0 < q)
    (p : Path b e q seed Q₀ x Q v) (flat : Path b e q seed Q₀ X S (fun _ => 1))
    (hy : MonotoneOn y (Ici 0)) (hypos : ∀ s ≥ 0, 0 < y s)
    (ht : 0 ≤ t) (hT : 0 ≤ T) (matchShare : x t = X T) :
    t ≤ T ∧ modelUSpendingRatio 0 (X T) (y T) (b * log (S T / Q₀)) ≤
      x t / y t * (v t * exp (-(b * log (Q t / Q₀)))) := by
  let k := 1 + b * e
  have hk : 0 < k := by dsimp [k]; positivity
  have hQ₀ : 0 < Q₀ := p.initialStock ▸ p.stock 0 le_rfl
  have hs : 0 < seed := p.start ▸ (p.share 0 le_rfl).1
  have hseed : seed ≤ x t := p.start ▸ p.share_mono hq
    (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩) ⟨ht, le_rfl⟩ ht
  obtain ⟨F,hF⟩ := clock_exists (r := b*e/k) hq (show 0 ≤ k/(q*Q₀) by positivity)
    hs hseed (p.share t ht).2
  have htime := (p.clock_bounds hb he hq ht hF).1
  have htimeF := (flat.clock_bounds hb he hq hT (matchShare ▸ hF)).2 (fun _ => rfl)
  have horder : t ≤ T := by rw [matchShare, ← htimeF] at htime; exact htime
  refine ⟨horder, ?_⟩
  let z := log (Q t / Q₀)
  let w := log (S T / Q₀)
  have hB := flat.stock_sandwich hb he hq hT
  simp only [one_mul] at hB
  have hBE := le_antisymm hB.1 hB.2
  have hup := (p.stock_sandwich hb he hq ht).2
  rw [matchShare, hBE] at hup
  change exp (k*z) ≤ v t * exp (k*w) at hup
  have hv := p.one_le_usage ht
  have hvpos := zero_lt_one.trans_le hv
  have hlog := log_le_log (exp_pos _) hup
  rw [log_mul hvpos.ne' (exp_ne_zero _), log_exp, log_exp] at hlog
  have hbw : b*(z-w) ≤ log (v t) := by
    by_cases hh : z ≤ w
    · exact (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hh)).trans (log_nonneg hv)
    · have hbk : b ≤ k := by dsimp [k]; nlinarith [mul_pos hb he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hbk) (sub_nonneg.mpr (le_of_not_ge hh))]
  have hbills : exp (-(b*w)) ≤ v t * exp (-(b*z)) := by
    rw [← exp_log hvpos, ← exp_add]
    apply exp_le_exp.mpr
    linarith
  have hshares : X T / y T ≤ x t / y t := by
    rw [← matchShare]
    exact div_le_div_of_nonneg_left (p.share t ht).1.le (hypos t ht) (hy ht hT horder)
  unfold modelUSpendingRatio
  simp only [sub_zero, neg_one_mul]
  exact mul_le_mul hshares hbills (exp_pos _).le (div_nonneg (p.share t ht).1.le (hypos t ht).le)

/-- Every forward solution reaches each first-half adoption share above its seed. -/
theorem Path.reaches {b e q seed Q₀ s : ℝ} {X S v : ℝ → ℝ}
    (p : Path b e q seed Q₀ X S v) (hb : 0 < b) (he : 0 < e)
    (hq : 0 < q) (hs : seed ≤ s) (hhalf : s ≤ 1/2) : ∃ T ≥ 0, X T = s := by
  have hseed : 0 < seed := p.start ▸ (p.share 0 le_rfl).1
  have hQ₀ : 0 < Q₀ := p.initialStock ▸ p.stock 0 le_rfl
  let T := 2 / (q * seed)
  have hT : 0 < T := by dsimp [T]; positivity
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h1 : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hcont : ContinuousOn X (Icc 0 T) := fun u hu => (p.adoption u hu.1).continuousAt.continuousWithinAt
  have hend : s ≤ X T := by
    by_contra! h
    obtain ⟨c,hc,hder⟩ := exists_hasDerivAt_eq_slope X _ hT hcont (fun u hu => p.adoption u hu.1.le)
    have hm := p.share_mono hq (T := T)
    have hc' : c ∈ Icc 0 T := ⟨hc.1.le, hc.2.le⟩
    have hsc : seed ≤ X c := p.start ▸ hm h0 hc' hc.1.le
    have hch := (hm hc' h1 hc.2.le).trans (h.le.trans hhalf)
    have hstock : Q₀ ≤ S c := by
      rw [← p.initialStock]
      exact grows (f := S) (T := T) (fun u hu =>
        ⟨_, mul_nonneg (p.share u hu.1).1.le (zero_le_one.trans (p.one_le_usage hu.1)),
          p.experience u hu.1⟩) h0 hc' hc.1.le
    have hlog := log_nonneg ((one_le_div hQ₀).mpr hstock)
    have hspeed := one_le_exp (show 0 ≤ e * (b * log (S c / Q₀)) by positivity)
    have hlow : q * seed * (1/2) * 1 ≤
        q * X c * (1-X c) * exp (e*(b*log (S c / Q₀))) := by
      have hxpos := (p.share c hc.1.le).1
      have hrem := sub_pos.mpr (p.share c hc.1.le).2
      have hfrac : (1:ℝ)/2 ≤ 1-X c := by linarith
      gcongr
    rw [hder, p.start, sub_zero] at hlow
    have hmul := (le_div_iff₀ hT).mp hlow
    have hid : q * seed * (1/2) * 1 * T = 1 := by dsimp [T]; field_simp
    rw [hid] at hmul
    linarith [(p.share T hT.le).2]
  obtain ⟨T',ht',hX⟩ := intermediate_value_Icc hT.le hcont
    (show s ∈ Icc (X 0) (X T) from ⟨p.start ▸ hs, hend⟩)
  exact ⟨T',ht'.1,hX⟩

/-- **Universal Model U window.** Certify the flat price-drop threshold once
at a share `cut` between launch and half penetration. Every forward path
reaches this share (`Path.reaches`), and beats its same-date frozen-price
comparator throughout the remaining window. -/
theorem theoremU_flatUsage_window {b e q seed Q₀ : ℝ} {x Q v X S y : ℝ → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (he : 0 < e) (hq : 0 < q)
    (p : Path b e q seed Q₀ x Q v) (flat : Path b e q seed Q₀ X S (fun _ => 1))
    (hy : ∀ t ≥ 0, HasDerivAt y (q * y t * (1-y t)) t)
    (hy01 : ∀ t ≥ 0, 0 < y t ∧ y t < 1) (hy0 : y 0 = seed)
    (hinit : seed / Q₀ ≤ q) {cut : ℝ} (hcut : cut ∈ Icc seed (1/2))
    (hthreshold : thresholdB b 0 e ≤ b / (1+b*e) *
      log (flatState ((1+b*e)/(q*Q₀)) seed cut)) :
    ∀ t ≥ 0, cut ≤ x t → x t ≤ 1/2 →
      1 < x t / y t * (v t * exp (-(b * log (Q t / Q₀)))) := by
  intro t ht hlo hhalf
  have hQ₀ : 0 < Q₀ := p.initialStock ▸ p.stock 0 le_rfl
  have hc : 0 ≤ (1+b*e)/(q*Q₀) := by positivity
  have hremain := sub_pos.mpr (p.share t ht).2
  have hstate : flatState ((1+b*e)/(q*Q₀)) seed cut ≤
      flatState ((1+b*e)/(q*Q₀)) seed (x t) := by
    unfold flatState
    have := log_le_log hremain (sub_le_sub_left hlo 1)
    gcongr
  have hpos := zero_lt_one.trans_le (flatState_one_le hc hcut.1 (hlo.trans_lt (p.share t ht).2))
  have hlaunch := hthreshold.trans (mul_le_mul_of_nonneg_left (log_le_log hpos hstate)
    (show 0 ≤ b/(1+b*e) by positivity))
  have hseed : seed ≤ x t := p.start ▸ p.share_mono hq
    (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩) ⟨ht, le_rfl⟩ ht
  obtain ⟨T,hT,hmatch⟩ := flat.reaches hb he hq hseed hhalf
  have hB := flat.stock_sandwich hb he hq hT
  simp only [one_mul] at hB
  rw [← hmatch, le_antisymm hB.1 hB.2, log_exp] at hlaunch
  have hk : 0 < 1+b*e := by positivity
  rw [show b / (1+b*e) * ((1+b*e)*log (S T / Q₀)) = b*log (S T / Q₀) by field_simp] at hlaunch
  have hstrict := theoremB_strict (epsU := 0) hb hb1 (by norm_num) he hq flat.adoption hy
    (by simpa using flat.experience) flat.share hy01 flat.stock flat.start hy0 flat.initialStock
    (by simpa using hinit) T hT hlaunch (hmatch ▸ hhalf)
  have hym : MonotoneOn y (Ici 0) := by
    intro a ha d hd had
    apply grows (f := y) (T := d) ?_ (show a ∈ Icc 0 d from ⟨ha,had⟩) ⟨hd,le_rfl⟩ had
    intro u hu
    refine ⟨_, ?_, hy u hu.1⟩
    exact (mul_pos (mul_pos hq (hy01 u hu.1).1) (sub_pos.mpr (hy01 u hu.1).2)).le
  exact hstrict.trans_le (compare_at_share hb hb1 he hq p flat hym
    (fun u hu => (hy01 u hu).1) ht hT hmatch.symm).2

end Jevons.FlatUsage
