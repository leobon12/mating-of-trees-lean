import MoT.ItemsSupA2
import MoT.FullEE

/-!
# Supplement to items 1.2 to 1.5, part 2: the field clause of 1.4, and all clauses of 1.5, in another embedding (deterministic)

`field_back`: clause 4 of `item_1_4`. `good_move`: clauses 2 to 5 of `item_1_5` hold for a decorated plane in the chart `z ↦ a z` if they hold for
the plane itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk13 MoT.S16RB MoT.S13R1
open scoped NNReal ENNReal Real Classical

namespace MoT.Items.Sup

variable {γ : ℝ}

/-! ## The field in the beads of a wedge -/

/-- Clause 4 of `item_1_4` for one bead. -/
def FieldOk (γ : ℝ) (h : HField) (c : Curve) : Prop :=
  QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧ qArea γ h c.finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧
    ∀ h' : HField, NegSobolev (1 / 8) h' →
      restrictField (win (H \ c.finiteTrace)) h' = restrictField (win (H \ c.finiteTrace)) h → h' = h

theorem trace_pre {a : ℂ} {τ : ℝ ≃o ℝ} {c c' : Curve} (h : Moved a⁻¹ τ c c') : c'.finiteTrace = (fun z => a * z) ⁻¹' c.finiteTrace := by
  have ha : a ≠ 0 := by have := h.ne; simpa using this
  ext z
  show pt z ∈ c'.trace ↔ pt (a * z) ∈ c.trace
  rw [h.trace]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [← mul_pt, ← e, mul_inv_right ha]
  · intro hz
    exact ⟨_, hz, by rw [mul_pt, inv_mul_cancel_left₀ ha]⟩

theorem chg_back {U : Window} {a : ℂ} (ha : a ≠ 0) (hc : Conf (mulChart a) U U) (hc' : Conf (mulChart a⁻¹) U U) (f : Fld U) :
    chg γ U (mulChart a⁻¹) (chg γ U (mulChart a) f) = f := by
  rw [chg_comp γ hc hc', show mulChart a ∘ mulChart a⁻¹ = id from funext fun z => mul_inv_cancel_left₀ ha z, S03S2.chg_incl γ le_rfl, S08H.rest_self]

theorem neg_back {U : Window} {a : ℂ} (ha : a ≠ 0) (hc : Conf (mulChart a) U U) (hc' : Conf (mulChart a⁻¹) U U) {f : Fld U}
    (H : NegSobolev (1 / 8) (chg γ U (mulChart a) f)) : NegSobolev (1 / 8) f := by
  rw [← chg_back (γ := γ) ha hc hc' f]; exact S15O3.chg_neg γ hc' (by norm_num) (by norm_num) H

variable {r r' : RawChain (Dec hWin 1)}

/-- **The field clause goes over to the other list.** -/
theorem field_back (K : Lk γ r r') (hr : RegChain γ (forget r)) (F : ∀ i l h c, r' i = some (l, h, c) → FieldOk γ h (c 0)) :
    ∀ i l h c, r i = some (l, h, c) → FieldOk γ h (c 0) := by
  intro i l h c e
  obtain ⟨l', e'⟩ := obj_at K e
  obtain ⟨-, f2, f3, f4⟩ := F _ _ _ _ e'
  have hp := fac_pos K i
  have h0 : (fac K i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have hL := (hr.area _ _ _ (forget_some e)).1
  have hc := conf_mul_half hp
  have hc' : Conf (mulChart (fac K i : ℂ)⁻¹) hWin hWin := by rw [← Complex.ofReal_inv]; exact conf_mul_half (inv_pos.2 hp)
  have ht := trace_pre (tm_moved hp (c 0))
  refine ⟨hL.limit, ?_, neg_back h0 hc hc' f3, unique_back h0 hc hc' ?_ (fun z hz => (interior_subset hz).1) (fun z hz => (interior_subset hz).1) f4⟩
  · change qArea γ (dl γ (fac K i) h) _ = 0 at f2
    rw [area_all hL hp, ht, image_preimage_eq _ (mul_left_surjective₀ h0)] at f2
    exact f2
  · rw [ht, preimage_sdiff]
    congr 1
    ext z
    show 0 < z.im ↔ 0 < ((fac K i : ℂ) * z).im
    rw [Complex.im_ofReal_mul, mul_pos_iff_of_pos_left hp]

/-! ## The cone -/

/-- Clause 4 of `item_1_5` for the list `d` of the pieces of `q`. -/
def ConeWelds (γ : ℝ) (q : Dec ⊤ 1) (d : CutData) : Prop :=
  ∃ (ℓ : ℝ → ℝ≥0∞) (p₀ : ℝ≥0∞ → Sph), StrictMonoOn ℓ unitInterval ∧ ContinuousOn ℓ unitInterval ∧ ℓ 0 = 0 ∧ ℓ 1 = ⊤ ∧
    (∀ s m x, (d.out m).isSome → 0 < x → ℓ ((d.piece m).u s x) = bankPos γ d.out s m x) ∧
    (∀ u ∈ unitInterval, p₀ (ℓ u) = (q.2 0).run u) ∧ Anc.ConeRealization γ d.out p₀ (fun m => (d.piece m).F) ∧
    ∀ p G, Anc.ConeRealization γ d.out p G →
      ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p (ℓ u) = atInfinity (mulChart a) ((q.2 0).run u)) ∧
        ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half

theorem cone_real {b : ℂ} (hb : b ≠ 0) {r : RawChain HField} {p : ℝ≥0∞ → Sph} {G : ℕ → SphereMap} (H : ConeRealization γ r p G) :
    ConeRealization γ r (mul b ∘ p) fun m => mul b ∘ G m := by
  have hc := continuous_mulSph hb
  refine ⟨hc.comp H.cont, by rw [Function.comp, H.start]; exact mul_zero' b, by rw [Function.comp, H.finish]; rfl, fun m hm => ?_,
    fun m m' hm hm' h => H.distinct m m' hm hm' ?_, ?_⟩
  · obtain ⟨U, h1, h2⟩ := H.conf m hm
    refine ⟨mul b '' U, ?_, unif_mul hb h2⟩
    have := isComp_mul hb h1
    rwa [image_compl_eq (show Function.Bijective (mul b) from (mulHomeo hb).bijective), ← range_comp] at this
  · rw [image_comp, image_comp] at h
    exact (mul_inj hb).image_injective h
  · obtain ⟨T, h1, h2⟩ := H.land
    exact ⟨T, h1, fun s m x hm hx hT => (hc.tendsto _).comp (h2 s m x hm hx hT)⟩

section

variable {q : Dec ⊤ 1} {a : ℂ} {τ : ℝ ≃o ℝ} (ha : a ≠ 0) (hτ : Moved a⁻¹ τ (q.2 0) ((mulDec γ a q).2 0)) {d : CutData}
include ha hτ

theorem cone_back (H : ConeWelds γ (mulDec γ a q) (moveList a⁻¹ τ d)) : ConeWelds γ q d := by
  obtain ⟨ℓ, p₀, h1, h2, h3, h4, h5, h6, R, U⟩ := H
  have hu : ∀ {u}, u ∈ unitInterval → τ u ∈ unitInterval := fun h => hτ.mem_Icc.2 h
  refine ⟨ℓ ∘ τ, mul a ∘ p₀, fun u h v h' huv => h1 (hu h) (hu h') (τ.strictMono huv), h2.comp τ.continuous.continuousOn fun u h => hu h,
    by rw [Function.comp, hτ.zero, h3], by rw [Function.comp, hτ.one, h4], h5, fun u u0 => ?_, ?_, fun p G hR => ?_⟩
  · show mul a (p₀ (ℓ (τ u))) = _
    rw [h6 _ (hu u0), hτ.run, mul_inv_right ha]
  · have := cone_real ha R
    rwa [show (fun m => mul a ∘ ((moveList a⁻¹ τ d).piece m).F) = fun m => (d.piece m).F from
      funext fun m => funext fun x => mul_inv_right ha _] at this
  · obtain ⟨b, hb, b1, b2⟩ := U p G hR
    refine ⟨b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), fun u u0 => ?_, fun m hm x hx => ?_⟩
    · show p (ℓ (τ u)) = _
      rw [b1 _ (hu u0), hτ.run]; exact mul_mul b a⁻¹ _
    · rw [b2 m hm hx]; exact mul_mul b a⁻¹ _

omit ha hτ in
theorem matched_back (H : Matched γ (moveList a⁻¹ τ d) .left (moveList a⁻¹ τ d) .right) : Matched γ d .left d .right :=
  ⟨H.1, H.2.1, fun m m' x y hm hm' hx hy =>
    Iff.trans (and_congr_right fun _ => τ.injective.eq_iff.symm) (H.2.2 m m' x y hm hm' hx hy)⟩

end

/-- Clauses 2 to 5 of `item_1_5` for the decorated plane `q`, with the good event of the area. -/
structure ConeOk (γ : ℝ) (q : Dec ⊤ 1) : Prop where
  list : ∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)
  weld : ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) → Matched γ d .left d .right ∧ ConeWelds γ q d
  area : Sk03.AreaGood γ (restrictField deletedPlane q.1)
  null : planeArea γ q.1 (q.2 0).finiteTrace = 0
  sob : NegSobolev (1 / 8) q.1
  only : ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
    restrictField (win ((q.2 0).finiteTrace)ᶜ) h' = restrictField (win ((q.2 0).finiteTrace)ᶜ) q.1 → h' = q.1

theorem area_move (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {a : ℂ} (ha : a ≠ 0) :
    Sk03.AreaGood γ (restrictField deletedPlane (chg γ ⊤ (mulChart a) h)) := by
  have hf := S05M4.conf_del ha
  have := (S03A4.area_chart hγ H hf).1
  rwa [S03S2.chg_rest γ hf le_top, ← S03S2.rest_chg γ (conf_mul_plane ha) le_top] at this

/-- **All clauses hold in every chart `z ↦ a z`.** -/
theorem good_move (hγ : γ ∈ Ioo 0 2) {q : Dec ⊤ 1} (G : ConeOk γ q) {a : ℂ} (ha : a ≠ 0) : ConeOk γ (mulDec γ a q) := by
  have hi := inv_ne_zero ha
  have back : mulDec γ a⁻¹ (mulDec γ a q) = q := by
    rw [mulDec_mul γ ha hi (conf_mul_plane ha) (conf_mul_plane hi), mul_inv_cancel₀ ha, mulDec_one]
  obtain ⟨τ, h1⟩ := exists_time hi (q.2 0)
  obtain ⟨σ, h2⟩ := exists_time (inv_ne_zero hi) ((mulDec γ a q).2 0)
  have h2' : Moved a⁻¹⁻¹ σ ((mulDec γ a q).2 0) ((mulDec γ a⁻¹ (mulDec γ a q)).2 0) := h2
  have hF : ((mulDec γ a q).2 0).finiteTrace = (fun z => a * z) ⁻¹' (q.2 0).finiteTrace := trace_pre h1
  have hF' : (q.2 0).finiteTrace = (fun z => a⁻¹ * z) ⁻¹' ((mulDec γ a q).2 0).finiteTrace := by
    have := trace_pre h2'; rwa [back] at this
  refine ⟨?_, fun d hd => ?_, area_move hγ G.area ha, ?_, S15O3.chg_neg γ (conf_mul_plane ha) (by norm_num) (by norm_num) G.sob, ?_⟩
  · obtain ⟨d, hd⟩ := G.list
    exact ⟨_, slitCut_move ha h1 hd⟩
  · have hd' := slitCut_move hi h2' hd
    rw [back] at hd'
    obtain ⟨w1, w2⟩ := G.weld _ hd'
    exact ⟨matched_back w1, cone_back hi h2' (by rw [back]; exact w2)⟩
  · have e := Full.area_mul hγ G.area hi
    rw [inv_inv] at e
    show planeArea γ (chg γ ⊤ (fun z => a * z) q.1) _ = 0
    rw [e, (Full.mul_me hi).map_apply, ← hF']; exact G.null
  · refine unique_back (γ := γ) (h := (mulDec γ a q).1) hi (conf_mul_plane hi) (conf_mul_plane (inv_ne_zero hi)) (A' := ((q.2 0).finiteTrace)ᶜ)
      (by rw [hF']; rfl) le_top le_top ?_
    rw [show chg γ ⊤ (mulChart a⁻¹) (mulDec γ a q).1 = q.1 from congrArg Prod.fst back]
    exact G.only

end MoT.Items.Sup
