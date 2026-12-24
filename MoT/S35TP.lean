import MoT.S35TPA
import MoT.Sk35JoinA

/-!
# Lemma 35.1, last sentence: the rules and the marked paths give the full topology

Text, lines 17540 to 17558: "These rules and the marked paths give the full topology." Main theorem `full_topology`; `determined` is the same for two
arbitrary spaces, without probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35TP

open For S35S4B

section Two

variable {γ : ℝ} {e : Side} {s : Zip.SideCode γ} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {Q : ℝ → Y} {Q' : ℝ → Y'}
  {φ : Zip.falls s.path → Sph → Y} {φ' : Zip.falls s.path → Sph → Y'} {g g' : Zip.falls s.path → HField}

/-- "Extend continuously on each circle": (slidepass) at almost every `z` gives it at every `z`. -/
theorem pass_all (A : Obeys e s Q φ g) (hlow : ∀ r m : ℝ, ∃ v < r, s.path v < m) (r : Zip.falls s.path)
    (hb : ContinuousOn (Zip.zPt γ e (g r)) (Ioo 0 (-Lev.jump s.path r)))
    (hm : MapsTo (Zip.zPt γ e (g r)) (Ioo 0 (-Lev.jump s.path r)) (closure half)) :
    ∀ z ∈ Ioo 0 (-Lev.jump s.path r), φ r (Zip.zPt γ e (g r) z) = Q (sSup {v | v < r ∧ s.path v < s.path r + z}) := by
  intro z hz
  have := A.metr
  set S : ℝ → Set ℝ := fun z => {v | v < r ∧ s.path v < s.path r + z} with hS
  have hne : ∀ z, (S z).Nonempty := fun z => by
    obtain ⟨v, h1, h2⟩ := hlow r (s.path r + z); exact ⟨v, h1, h2⟩
  have hbd : ∀ z, BddAbove (S z) := fun z => ⟨r, fun v hv => hv.1.le⟩
  have hT : Tendsto (fun z => sSup (S z)) (𝓝[<] z) (𝓝 (sSup (S z))) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨v, hv, hav⟩ := exists_lt_of_lt_csSup (hne z) ha
      have h1 : s.path v - s.path r < z := by linarith [hv.2]
      filter_upwards [Ioo_mem_nhdsLT h1] with w hw
      exact hav.trans_le (le_csSup (hbd w) ⟨hv.1, by linarith [hw.1]⟩)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (csSup_le_csSup (hbd z) (hne w) fun v hv => ⟨hv.1, hv.2.trans (by linarith [mem_Iio.1 hw])⟩).trans_lt ha
  have hZ : ContinuousOn (fun z => φ r (Zip.zPt γ e (g r) z)) (Ioo 0 (-Lev.jump s.path r)) := (A.disk_cont r).comp hb hm
  have h1 : Tendsto (fun z => φ r (Zip.zPt γ e (g r) z)) (𝓝[<] z) (𝓝 (φ r (Zip.zPt γ e (g r) z))) :=
    ((hZ z hz).continuousAt (Ioo_mem_nhds hz.1 hz.2)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_frequently_eq h1 ((A.cont.tendsto _).comp hT) fun hcon => ?_
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hz.1).1 hcon
  have h2 := (ae_restrict_iff' measurableSet_Ioo).1 (A.slidepass r)
  have h3 : volume (Ioo (max a 0) z) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 h2)
    have h4 : ¬ φ r (Zip.zPt γ e (g r) w) = Q (sSup (S w)) := hsub ⟨(le_max_left _ _).trans_lt hw.1, hw.2⟩
    exact fun h5 => h4 (h5 ⟨(le_max_right _ _).trans_lt hw.1, hw.2.trans hz.2⟩)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  have := max_lt (mem_Iio.1 ha) hz.1
  linarith

/-- **Two spaces which obey the rules with the same marked path**: there is exactly one homeomorphism which carries the one figure to the other. The
three hypotheses speak of the path and of the disks only: the path falls below every level towards `-∞`; the length coordinate of each disk runs
continuously through its boundary without the root, and it does not depend on the chart. -/
theorem determined (A : Obeys e s Q φ g) (B : Obeys e s Q' φ' g') (hlow : ∀ r m : ℝ, ∃ v < r, s.path v < m)
    (hb : ∀ r : Zip.falls s.path, ContinuousOn (Zip.zPt γ e (g r)) (Ioo 0 (-Lev.jump s.path r)) ∧
      Zip.zPt γ e (g r) '' Ioo 0 (-Lev.jump s.path r) = range realPt)
    (hc : ∀ r, ∀ a b : ℝ, 0 < a → ∀ z,
      Zip.zPt γ e (g r) z = atInfinity (affChart a b) (Zip.zPt γ e (chg γ hWin (affChart a b) (g r)) z)) :
    ∃! Φ : Y' ≃ₜ Y, Carries γ Q' φ' g' Q φ g Φ := by
  have hreal : ∀ x : ℝ, realPt x ∈ closure half := Lib.N2_9.realPt_mem_closure_half
  choose a b ha hg using fun r => same_of_mk ((A.mark r).1.trans (B.mark r).1.symm)
  -- the coordinate in the two charts
  have hz : ∀ r v, Zip.zPt γ e (g r) v = atInfinity (affChart (a r) (b r)) (Zip.zPt γ e (g' r) v) := fun r v => by
    rw [hg r]; exact hc r _ _ (ha r) v
  have hz' : ∀ r v, Zip.zPt γ e (g' r) v = atInfinity (affChart (a r)⁻¹ (-(b r / a r))) (Zip.zPt γ e (g r) v) := fun r v => by
    rw [hz, affSph_inv' _ (ha r)]
  have hon : ∀ (r : Zip.falls s.path) (x : ℝ), ∃ v ∈ Ioo 0 (-Lev.jump s.path r), Zip.zPt γ e (g' r) v = realPt x := fun r x => by
    obtain ⟨v, hv, h⟩ : realPt (a r * x + b r) ∈ Zip.zPt γ e (g r) '' Ioo 0 (-Lev.jump s.path r) := (hb r).2 ▸ mem_range_self _
    exact ⟨v, hv, by rw [hz', h, ← affSph_real, affSph_inv' _ (ha r)]⟩
  have m1 : ∀ r : Zip.falls s.path, MapsTo (Zip.zPt γ e (g r)) (Ioo 0 (-Lev.jump s.path r)) (closure half) := fun r v hv => by
    obtain ⟨x, hx⟩ : Zip.zPt γ e (g r) v ∈ range realPt := (hb r).2 ▸ mem_image_of_mem _ hv
    exact hx ▸ hreal x
  have m2 : ∀ r : Zip.falls s.path, MapsTo (Zip.zPt γ e (g' r)) (Ioo 0 (-Lev.jump s.path r)) (closure half) := fun r v hv => by
    rw [hz']; exact affSph_closed _ (inv_pos.2 (ha r)) (m1 r hv)
  have c2 : ∀ r : Zip.falls s.path, ContinuousOn (Zip.zPt γ e (g' r)) (Ioo 0 (-Lev.jump s.path r)) := fun r =>
    ((continuous_affSph _ (inv_pos.2 (ha r))).comp_continuousOn (hb r).1).congr fun v _ => hz' r v
  have R : Rel Q Q' φ φ' a b := ⟨ha, fun r x => by
    obtain ⟨v, hv, h⟩ := hon r x
    refine ⟨sSup {v' | v' < r ∧ s.path v' < s.path r + v}, ?_, ?_⟩
    · rw [← h]; exact pass_all B hlow r (c2 r) (m2 r) v hv
    · rw [← h, ← hz]; exact pass_all A hlow r (hb r).1 (m1 r) v hv⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeo A B R
  refine ⟨Φ, ⟨fun t => (hΦ _).unique A B (.inl ⟨t, rfl, rfl⟩), fun r => ⟨a r, b r, ha r, hg r, fun w hw =>
    (hΦ _).unique A B (img_closed A B R r hw)⟩⟩, fun Ψ hΨ => Homeomorph.ext fun y => ?_⟩
  refine Img.unique (a := a) (b := b) A B (x := y) ?_ (hΦ y)
  rcases B.cover y with ⟨t, rfl⟩ | ⟨r, w, hw, rfl⟩
  · exact .inl ⟨t, rfl, hΨ.1 t⟩
  · refine .inr ⟨r, w, hw, rfl, ?_⟩
    obtain ⟨c, d, h0, h1, h2⟩ := hΨ.2 r
    have key : ∀ x : ℝ, a r * x + b r = c * x + d := fun x => by
      obtain ⟨v, -, h⟩ := hon r x
      have h3 := hc r c d h0 v
      rw [← h1, hz r v, h, affSph_real, affSph_real] at h3
      exact Complex.ofReal_injective (OnePoint.coe_injective h3)
    have k0 := key 0
    have k1 := key 1
    have hbd : b r = d := by linarith
    have hac : a r = c := by linarith
    rw [h2 w (subset_closure hw), hbd, hac]

end Two

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- **Lemma 35.1, last sentence [all sides, all lists, all spaces at once].** Text, lines 17540 to 17558: "The doubly forested side has the following
intrinsic description. For `s < t`, `P(s) = P(t)` iff `Y_s = Y_t = inf_{s ≤ v < t} Y_v`. Every jump disk is attached by its root to `P(r)` and by its
length coordinate `z ∈ (0, l_r)` to `P(sup {v < r : Y_v < Y_r + z})`. … It suffices to make the identification on a full-length set and extend
continuously on each circle. **These rules and the marked paths give the full topology.**"

Almost surely, for each side `e` and each list `d` of its exterior beads: let `s` be the marked two-sided path of this side, `S` the actual doubly
forested side, with its topology, and `Q` its contour `P(t)`. Then there are maps `φ r` and fields `g r`, one for each jump `r` of the path, with
1. they are the actual disks of the side: `φ r` is, on the closed half-plane with `∞`, the disk of the time `r`, with the field `g r`, and there is no
   other disk of the time `r`;
2. the actual side obeys the rules (`Obeys`) for the marked path `s`;
3. path and marks determine the space with its topology: if any space `Y`, with a contour `Q'`, disks `φ'` and fields `g'`, obeys the same rules for
   the same marked path `s`, then there is exactly one homeomorphism `Φ` from `Y` to the actual side which carries `P'(t)` to `P(t)` for all `t`, and
   the disk of each jump to the disk of the same jump, with chart and field (`Carries`). -/
theorem full_topology (hγ : Zip.Range γ) (H : Zip.Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e d, Zip.IsExtList γ (h ω, c ω) e d →
      let s := Zip.codeOf γ (h ω, c ω) (fun e => F e ω) e
      let X := Zip.forestOf γ (h ω, c ω) e
      let S := Zip.sideSpace γ d.out X (F e ω)
      let Q : ℝ → S := fun t => ⟨Zip.skel γ d.out X (F e ω) t, Zip.skel_mem d.out X (F e ω) t⟩
      ∃ (φ : Zip.falls s.path → Sph → S) (g : Zip.falls s.path → HField),
        (∀ r : Zip.falls s.path, (∃ φ₀, Zip.DiskAt γ d.out X (F e ω) r φ₀ (g r)) ∧
          ∀ φ₀ g₀, Zip.DiskAt γ d.out X (F e ω) r φ₀ g₀ → g₀ = g r ∧ ∀ w ∈ closure half, (φ r w : For.Pos) = φ₀ w) ∧
        Obeys e s Q φ g ∧
        ∀ (Y : Type*) [TopologicalSpace Y] (Q' : ℝ → Y) (φ' : Zip.falls s.path → Sph → Y) (g' : Zip.falls s.path → HField),
          Obeys e s Q' φ' g' → ∃! Φ : Y ≃ₜ S, Carries γ Q' φ' g' Q φ g Φ := by
  filter_upwards [Sk35.ae_sideSlide hγ H] with ω hω e d hd
  have A := hω e d hd
  intro s X S Q
  choose φ₀ g hD using fun r : Zip.falls s.path => A.disk r r.2
  let φ : Zip.falls s.path → Sph → S := fun r w =>
    if hw : w ∈ closure half then ⟨φ₀ r w, (A.closed _ _ _ (hD r)).1 hw⟩ else Q 0
  have hφ : ∀ r, ∀ w ∈ closure half, (φ r w : For.Pos) = φ₀ r w := fun r w hw => by simp only [φ, dite_eq_left hw]
  have hh : ∀ {w}, w ∈ half → w ∈ closure half := fun hw => subset_closure hw
  have hpole : pole ∈ closure half := Lib.N1_1.pole_mem_closure_half
  have hval : ∀ r, ∀ y : S, y ∈ φ r '' half → (y : For.Pos) ∈ φ₀ r '' half := by
    rintro r _ ⟨w, hw, rfl⟩; exact ⟨w, hw, (hφ r w (hh hw)).symm⟩
  have O : Obeys e s Q φ g :=
    { slidetime := fun t t' ht => Subtype.ext_iff.trans (A.fibre t t' ht)
      mark := fun r => ⟨(A.mark _ _ _ (hD r)).2.1, (A.mark _ _ _ (hD r)).2.2.1⟩
      root := fun r => Subtype.ext ((hφ r _ hpole).trans (A.mark _ _ _ (hD r)).2.2.2)
      slidepass := fun r => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        obtain ⟨x, hx⟩ : Zip.zPt γ e (g r) z ∈ range realPt := (A.bdry _ _ _ (hD r)).2 ▸ mem_image_of_mem _ hz
        exact Subtype.ext ((hφ r _ (hx ▸ Lib.N2_9.realPt_mem_closure_half x)).trans (A.pass _ _ _ (hD r) z hz))
      metr := A.metr
      cont := A.cont.subtype_mk _
      proper := fun K hK => by
        have h1 := A.proper (Subtype.val '' K) (by rintro _ ⟨y, -, rfl⟩; exact y.2) (hK.image continuous_subtype_val)
        have h2 : Zip.skel γ d.out X (F e ω) ⁻¹' (Subtype.val '' K) = Q ⁻¹' K := by
          ext t
          exact ⟨fun ⟨y, hy, h⟩ => by rwa [show y = Q t from Subtype.ext h] at hy, fun ht => ⟨Q t, ht, rfl⟩⟩
        exact h2 ▸ h1
      cover := fun y => by
        have hy : (y : For.Pos) ∈ _ := A.union.subset y.2
        rcases hy with ⟨t, ht⟩ | ⟨r, ψ, k, z, hz, hr, h⟩
        · exact .inl ⟨t, Subtype.ext ht⟩
        · have hf := (A.mark _ _ _ hr).1
          refine .inr ⟨⟨r, hf⟩, pt z, ⟨z, hz, rfl⟩, Subtype.ext ?_⟩
          rw [hφ _ _ (hh ⟨z, hz, rfl⟩), h, (A.uniq _ _ _ _ _ hr (hD ⟨r, hf⟩)).1]
      disk_cont := fun r => continuousOn_iff_continuous_domRestrict.2 <| continuous_induced_rng.2 <|
        ((A.closed _ _ _ (hD r)).2.congr fun w hw => hφ r w hw).domRestrict
      disk_inj := fun r w hw v hv h => (A.open_inj _ _ _ (hD r)).1 hw hv (by rw [← hφ r w (hh hw), ← hφ r v (hh hv), h])
      disk_off := fun r => disjoint_left.2 fun y hy ⟨t, ht⟩ =>
        disjoint_left.1 (A.open_inj _ _ _ (hD r)).2 (hval r y hy) ⟨t, congrArg Subtype.val ht⟩
      disk_disj := fun r r' hr => disjoint_left.2 fun y hy hy' =>
        disjoint_left.1 (A.open_disj _ _ _ _ _ _ (hD r) (hD r') fun h => hr (Subtype.ext h)) (hval r y hy) (hval r' y hy')
      shrink := fun r w hr hw y => by
        have h1 := A.shrink (fun n => r n) (fun n => φ₀ (r n)) (fun n => g (r n)) w (Subtype.val_injective.comp hr) (fun n => hD _) hw y
        rw [tendsto_subtype_rng, tendsto_subtype_rng]
        refine (tendsto_congr fun n => hφ (r n) _ (hw n)).trans (h1.trans (tendsto_congr fun n => ?_))
        exact (A.mark _ _ _ (hD (r n))).2.2.2 }
  refine ⟨φ, g, fun r => ⟨⟨_, hD r⟩, fun ψ k hk => ?_⟩, O, fun Y _ Q' φ' g' B => ?_⟩
  · obtain ⟨h1, h2⟩ := A.uniq _ _ _ _ _ hk (hD r)
    exact ⟨h2, fun w hw => by rw [hφ r w hw, h1]⟩
  · exact determined O B A.low (fun r => A.bdry _ _ _ (hD r)) fun r => A.chart _ _ _ (hD r)

end MoT.S35TP
