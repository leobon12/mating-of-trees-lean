import MoT.Num.N24_8Affine
import MoT.Num.N24_8Core

/-!
# 24.8: the local description at real points under `z ↦ l z + τ`, second part

`turn_mv`: `RealTurn` (which side is hit, after how many turns) is moved by the affine map, with the same number of turns and the same side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N65_4Fin (Spot Landed turnAngle Before RealAt')
open IGBlueprint.Lib.N67_1Fin (Pic LandBoth RealTurn)
open QuantumZipper (Hbar)

namespace MoT.Num.N24_8

variable {l τ : ℝ} {A S X : Curve} {φ : ℝ → ℝ} {t : ℝ} {g g' : HField} {C : Set Sample} {k r : ℝ} {σ : Side} {p : Prop}

/-- The steps `b` moved by the affine map. -/
def mvB (l τ : ℝ) (b : Steps) : Steps := ⟨fun x => b.value (l⁻¹ * (x - τ)), b.changes.image fun x => l * x + τ⟩

theorem mvB_value (hl : 0 < l) (b : Steps) (x : ℝ) : (mvB l τ b).value (l * x + τ) = b.value x := by
  show b.value (l⁻¹ * (l * x + τ - τ)) = _
  rw [add_sub_cancel_right, inv_mul_cancel_left₀ hl.ne']

theorem mvB_mem (hl : 0 < l) (b : Steps) (x : ℝ) : l * x + τ ∈ (mvB l τ b).changes ↔ x ∈ b.changes := by
  show _ ∈ b.changes.image _ ↔ _
  rw [Finset.mem_image]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
  rwa [← mul_left_cancel₀ hl.ne' (add_right_cancel e)]

theorem near_mv (hl : 0 < l) {b : Steps} {θ y : ℝ} {P : ℝ → Prop} (h : Near b k θ σ y P) : Near (mvB l τ b) k θ σ (l * y + τ) P := by
  have hc : Tendsto (fun x : ℝ => l⁻¹ * (x - τ)) (𝓝[{x | 0 < σ.sign * (x - (l * y + τ))}] (l * y + τ)) (𝓝[{x | 0 < σ.sign * (x - y)}] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun x : ℝ => l⁻¹ * (x - τ) := by fun_prop
      have h2 := h1.tendsto (l * y + τ)
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ hl.ne'] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine (mv_side (τ := τ) hl σ _ _).1 ?_
      rw [mul_inv_cancel_left₀ hl.ne', sub_add_cancel]; exact hx
  exact hc.eventually h

theorem line_mv (hl : 0 < l) (y x : ℝ) : (linePiece y x).map (mvS l τ) = linePiece (l * y + τ) (l * x + τ) := by
  have hc : Continuous fun t : ℝ => realPt (y + t * (x - y)) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have h1 : linePiece y x = Curve.ofRaw ⟨fun u => realPt (y + u * (x - y)), hc.comp continuous_subtype_val⟩ := N17_2Chart.ofFun_eq fun u => rfl
  rw [h1, N17_2Chart.map_ofRaw (K := univ) isCompact_univ (fun _ => mem_univ _) (mvS_cont hl).continuousOn]
  refine (N17_2Chart.ofFun_eq fun u => ?_).symm
  show mvS l τ (realPt (y + u * (x - y))) = realPt (l * y + τ + u * (l * x + τ - (l * y + τ)))
  rw [mvS_real]; congr 1; ring

theorem fold_side (hl : 0 < l) (τ x : ℝ) : ∃ x₀, l * x₀ + τ = x := ⟨l⁻¹ * (x - τ), by rw [mul_inv_cancel_left₀ hl.ne', sub_add_cancel]⟩

/-- A cut, with the heights on the left bank if `p` holds. -/
def CutP (p : Prop) (k : ℝ) (g : HField) (r : ℝ) (σ : Side) (S A : Curve) (a t u : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (h : ℂ → ℂ) (η : ℂ → ℝ)
    (Φ : ℂ → ℂ) (ϕ : ℂ → ℝ) (Z : Set ℂ) (Y : ℝ) : Prop :=
  Cut k g r σ S A a t u f θ h η Φ ϕ Z Y ∧ (p → ∀ s ∈ Ioo a u, ∀ x : ℝ, x < 0 → h x = value (A.run s) → ReadAt k g h η x (-lam k))

/-- `Landed` and `LandBoth` together. -/
def LandP (p : Prop) (k : ℝ) (g : HField) (r : ℝ) (σ : Side) (S A : Curve) (t y : ℝ) : Prop :=
  ∀ a ∈ Ico (0 : ℝ) t, (A.part a t).openTrace ⊆ half → ∃ f θ', Tip r σ (seen S A t) y f θ' ∧
    ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutP p k g r σ S A a t u f θ' h η Φ ϕ Z Y

theorem landP_false {y : ℝ} : LandP False k g r σ S A t y ↔ Landed k g r σ S A t y := by
  constructor <;> intro H a ha hop <;> obtain ⟨f, θ, h1, h2⟩ := H a ha hop <;> refine ⟨f, θ, h1, fun t₀ h0 => ?_⟩ <;>
    obtain ⟨u, hu, h3, h, η, Φ, ϕ, Z, Y, c⟩ := h2 t₀ h0
  · exact ⟨u, hu, h3, h, η, Φ, ϕ, Z, Y, c.1⟩
  · exact ⟨u, hu, h3, h, η, Φ, ϕ, Z, Y, c, False.elim⟩

theorem landP_true {y : ℝ} : LandP True k g r σ S A t y ↔ LandBoth k g r σ S A t y := by
  constructor <;> intro H a ha hop <;> obtain ⟨f, θ, h1, h2⟩ := H a ha hop <;> refine ⟨f, θ, h1, fun t₀ h0 => ?_⟩ <;>
    obtain ⟨u, hu, h3, h, η, Φ, ϕ, Z, Y, c⟩ := h2 t₀ h0
  · exact ⟨u, hu, h3, h, η, Φ, ϕ, Z, Y, { c.1 with left := c.2 trivial }⟩
  · exact ⟨u, hu, h3, h, η, Φ, ϕ, Z, Y, c.toCut, fun _ => c.left⟩

namespace Mvd

variable (M : Mvd l τ A φ)
include M

theorem part {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) : (A.map (mvS l τ)).part (φ s) (φ u) = (A.part s u).map (mvS l τ) := M.pic.part s u hs hsu hu

theorem restart {b : Steps} {t y q : ℝ} (F : Fit l τ g g') (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioc t 1) (h : Restart C k b g r S A σ t y q) :
    Restart C k (mvB l τ b) g' (l * r + τ) (S.map (mvS l τ)) (A.map (mvS l τ)) σ (φ t) (l * y + τ) (φ q) := by
  obtain ⟨f, θ, w, c, h, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hco := mvS_cont (τ := τ) M.pos
  refine ⟨mv l τ ∘ f, θ, w, c, h, mvS l τ ∘ Ψ, ?_, h2, ?_, h4, h5, fun z hz => ?_, hco.comp_continuousOn h7, (mvS_inj M.pos).comp_injOn h8, ?_, fun x hx h0 hf => ?_⟩
  · rw [M.seen_mv S ht]; exact tip_mv M.pos h1
  · rw [F.coord M.pos h1.plate]; exact h3
  · show mvS l τ (Ψ (pt z)) = _; rw [h6 z hz]; rfl
  · rw [M.part ht.1 hq.1.le hq.2, ← h9]
    exact (N67_1Fin.map_map' (h7.mono h5) hco.continuousOn).symm
  · rw [M.seen_mv S ht] at hf
    have := h10 x hx h0 fun h => hf (mem_image_of_mem _ h)
    show (mv l τ (f x)).re ∈ _
    rw [mv_re, mvB_mem M.pos]; exact this

theorem read {f : ℂ → ℂ} {θ : ℂ → ℝ} {x v : ℝ} (F : Fit l τ g g') (hf : Plate f θ) (h : ReadAt k g f θ x v) : ReadAt k g' (mv l τ ∘ f) θ x v := by
  obtain ⟨J, h1, h2, h3⟩ := h
  exact ⟨J, h1, h2, by rw [F.coord M.pos hf]; exact h3⟩

theorem cut {a t u : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {h : ℂ → ℂ} {η : ℂ → ℝ} {Φ : ℂ → ℂ} {ϕ : ℂ → ℝ} {Z : Set ℂ} {Y : ℝ} (F : Fit l τ g g') (ha : 0 ≤ a) (ht : t ≤ 1)
    (hu : u ∈ Ioo a t) (hp : ∀ s ∈ Ioc a t, A.run s ≠ pole) (c : CutP p k g r σ S A a t u f θ h η Φ ϕ Z Y) :
    CutP p k g' (l * r + τ) σ (S.map (mvS l τ)) (A.map (mvS l τ)) (φ a) (φ t) (φ u) (mv l τ ∘ f) θ (mv l τ ∘ h) η Φ ϕ Z Y := by
  obtain ⟨c, cl⟩ := c
  have I : ∀ {s : ℝ}, s ∈ Ioc a t → s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨ha.trans hs.1.le, hs.2.trans ht⟩
  have huI := I ⟨hu.1, hu.2.le⟩
  have val : ∀ s ∈ Ioc a t, value ((A.map (mvS l τ)).run (φ s)) = mv l τ (value (A.run s)) := fun s hs => by rw [M.run (I hs), mvS_value (hp s hs)]
  have bnk : ∀ s' ∈ Ioo (φ a) (φ u), ∀ x : ℝ, (mv l τ ∘ h) x = value ((A.map (mvS l τ)).run s') → ∃ s ∈ Ioo a u, h x = value (A.run s) := fun s' hs' x e => by
    obtain ⟨s, hs, rfl⟩ := M.back ha huI.2 hs' hu.1.le
    rw [val s ⟨hs.1, hs.2.le.trans hu.2.le⟩] at e
    exact ⟨s, hs, mv_inj M.pos e⟩
  refine ⟨{ slit := ?_, bank := fun s' hs' x hx e => ?_, tip := c.tip, cpt := c.cpt, real := c.real, image := fun z hz => ?_, comp := fun z hz => ?_, arg := c.arg }, fun hP s' hs' x hx e => ?_⟩
  · rw [M.seen_mv S huI, val u ⟨hu.1, hu.2.le⟩]; exact slit_mv M.pos c.slit
  · obtain ⟨s, hs, e1⟩ := bnk s' hs' x e
    exact M.read F c.slit.plate (c.bank s hs x hx e1)
  · obtain ⟨s, hs, e⟩ := c.image z hz
    have hs1 : s ∈ Ioc a t := ⟨hu.1.trans_le hs.1, hs.2⟩
    refine ⟨φ s, ⟨M.strict.monotoneOn huI (I hs1) hs.1, M.strict.monotoneOn (I hs1) (I ⟨hu.1.trans hu.2, le_rfl⟩) hs.2⟩, ?_⟩
    rw [val s hs1, ← e]; rfl
  · show mv l τ (f z) = mv l τ (h (Φ z)); rw [c.comp z hz]
  · obtain ⟨s, hs, e1⟩ := bnk s' hs' x e
    exact M.read F c.slit.plate (cl hP s hs x hx e1)

theorem land {t y : ℝ} (F : Fit l τ g g') (ht : t ∈ Ioo (0 : ℝ) 1) (hy : A.run t = realPt y) (h : LandP p k g r σ S A t y) :
    LandP p k g' (l * r + τ) σ (S.map (mvS l τ)) (A.map (mvS l τ)) (φ t) (l * y + τ) := by
  have htI := Ioo_subset_Icc_self ht
  intro a' ha' hop
  obtain ⟨a, ha, rfl⟩ := M.back0 htI ha'
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ht.2.le⟩
  have hin : ∀ u ∈ Ioo a t, A.run u ∈ IGBlueprint.half := fun u hu => by
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu.1.le, hu.2.le.trans ht.2.le⟩
    refine (M.half huI).1 (hop ?_)
    rw [arc_open M.img (M.mem haI).1 ((M.lt haI htI).2 ha.2) (M.mem htI).2]
    exact mem_image_of_mem _ ⟨(M.lt haI huI).2 hu.1, (M.lt huI htI).2 hu.2⟩
  have hp : ∀ s ∈ Ioc a t, A.run s ≠ pole := fun s hs => by
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, hy]; exact OnePoint.coe_ne_infty _
    · intro h2; obtain ⟨z, -, h3⟩ := h2 ▸ hin s ⟨hs.1, h1⟩; exact OnePoint.coe_ne_infty _ h3
  obtain ⟨f, θ, h1, h2⟩ := h a ha (by rw [arc_open M.simple ha.1 ha.2 ht.2.le]; rintro _ ⟨u, hu, rfl⟩; exact hin u hu)
  refine ⟨mv l τ ∘ f, θ, by rw [M.seen_mv S htI]; exact tip_mv M.pos h1, fun t₀ h0 => ?_⟩
  obtain ⟨t₁, ht₁, h3⟩ : ∃ t₁ ∈ Ico (0 : ℝ) t, t₀ ≤ φ t₁ := by
    have h4 : 0 < φ t := (M.inner ht).1
    obtain ⟨t₁, h5, h6⟩ := M.back0 htI (a' := max t₀ 0) ⟨le_max_right _ _, max_lt h0 h4⟩
    exact ⟨t₁, h5, h6 ▸ le_max_left _ _⟩
  obtain ⟨u, hu, h4, h', η, Φ, ϕ, Z, Y, c⟩ := h2 t₁ ht₁.2
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu.1.le, hu.2.le.trans ht.2.le⟩
  exact ⟨φ u, ⟨(M.lt haI huI).2 hu.1, (M.lt huI htI).2 hu.2⟩, h3.trans_lt ((M.lt ⟨ht₁.1, ht₁.2.le.trans ht.2.le⟩ huI).2 h4), _, η, Φ, ϕ, Z, Y,
    M.cut F ha.1 ht.2.le hu hp c⟩

/-- **The description of a walk at a real point** is moved by the affine map. -/
theorem spot {t y ϑ : ℝ} {b : Steps} (F : Fit l τ g g') (h : Spot C k ϑ b g r S A σ t y) :
    Spot C k ϑ (mvB l τ b) g' (l * r + τ) (S.map (mvS l τ)) (A.map (mvS l τ)) σ (φ t) (l * y + τ) := by
  have ht := h.time
  have htI := Ioo_subset_Icc_self ht
  have hc : ∀ B : Curve, (B.map (mvS l τ)).trace = mvS l τ '' B.trace := fun B => N67_1Fin.trace_map' (mvS_cont M.pos).continuousOn
  have qI : ∀ {q : ℝ}, q ∈ Ioc t 1 → q ∈ Icc (0 : ℝ) 1 := fun hq => ⟨ht.1.le.trans hq.1.le, hq.2⟩
  have qφ : ∀ {q : ℝ}, q ∈ Ioc t 1 → φ q ∈ Ioc (φ t) 1 := fun hq => ⟨(M.lt htI (qI hq)).2 hq.1, (M.mem (qI hq)).2⟩
  -- the times just before `t`
  have low : ∀ a < t, ∃ a' < φ t, ∀ u' ∈ Ioo a' (φ t), ∃ u ∈ Ioo a t, 0 < u ∧ φ u = u' := fun a ha => by
    have hm : max a 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, (max_lt ha ht.1).le.trans ht.2.le⟩
    refine ⟨φ (max a 0), (M.lt hm htI).2 (max_lt ha ht.1), fun u' hu' => ?_⟩
    obtain ⟨u, hu, e⟩ := M.back hm.1 ht.2.le hu' (max_lt ha ht.1).le
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩, (le_max_right _ _).trans_lt hu.1, e⟩
  refine { simple := M.img, sub := ?_, time := M.inner ht, real := by rw [M.run htI, h.real, mvS_real], off := ?_, side := (mv_side M.pos σ _ _).2 h.side,
           arr := ?_, land := fun hl => ?_, acc := fun hl => ?_, go := ?_ }
  · rw [hc]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : MapsTo (mvS l τ) IGBlueprint.half IGBlueprint.half := fun x hx => (mvS_half M.pos).2 hx
    exact h1.closure (mvS_cont M.pos) (h.sub hx)
  · rw [hc]; rintro ⟨x, hx, e⟩
    rw [← mvS_real] at e
    exact h.off (mvS_inj M.pos e ▸ hx)
  · exact h.arr.imp (M.lands htI).2 (Or.imp (M.line htI).2 (M.acc ⟨ht.1, ht.2.le⟩).2)
  · exact landP_false.1 (M.land F ht h.real (landP_false.2 (h.land ((M.lands htI).1 hl))))
  · obtain ⟨a, ha, h1⟩ := h.acc ((M.acc ⟨ht.1, ht.2.le⟩).1 hl)
    obtain ⟨a', ha', h2⟩ := low a ha
    refine ⟨a', ha', fun u' hu' hlu x' hx' => ?_⟩
    obtain ⟨u, hu, hu0, rfl⟩ := h2 u' hu'
    have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu.2.trans ht.2⟩
    obtain ⟨x, rfl, hx⟩ := M.real_iff (Ioo_subset_Icc_self hu1) hx'
    obtain ⟨h3, h4⟩ := h1 u hu ((M.lands (Ioo_subset_Icc_self hu1)).1 hlu) x hx
    exact ⟨(mv_side M.pos σ _ _).2 h3, landP_false.1 (M.land F hu1 hx (landP_false.2 h4))⟩
  · rcases h.go with ⟨g1, y₁, hy₁, g2⟩ | ⟨g1, q, hq, g2, g3⟩
    · refine Or.inl ⟨near_mv M.pos g1, l * y₁ + τ, (mv_side M.pos σ _ _).2 hy₁, fun x' h1 h2 => ?_⟩
      obtain ⟨x, rfl⟩ := fold_side M.pos τ x'
      obtain ⟨q, hq, e⟩ := g2 x ((mv_side M.pos σ _ _).1 h1) ((mv_side' M.pos σ _ _).1 h2)
      exact ⟨φ q, qφ hq, by rw [M.part ht.1.le hq.1.le hq.2, e, line_mv M.pos]⟩
    · refine Or.inr ⟨near_mv M.pos g1, φ q, qφ hq, fun hl => ?_, fun hl => ?_⟩
      · exact M.restart F htI hq (g2 (hl.imp (M.lands htI).1 (M.line htI).1))
      · obtain ⟨h1, a, ha, h3⟩ := g3 ((M.acc ⟨ht.1, ht.2.le⟩).1 hl)
        obtain ⟨a', ha', h2⟩ := low a ha
        refine ⟨fun h => h1 ((mvB_mem M.pos b y).1 h), a', ha', fun u' hu' hlu x' hx' => ?_⟩
        obtain ⟨u, hu, hu0, rfl⟩ := h2 u' hu'
        have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, (hu.2.trans ht.2).le⟩
        obtain ⟨x, rfl, hx⟩ := M.real_iff hu1 hx'
        exact M.restart F hu1 ⟨hu.2.trans hq.1, hq.2⟩ (h3 u hu ((M.lands hu1).1 hlu) x hx)

end Mvd

/-- **`RealTurn` is moved by the affine map.** -/
theorem turn_mv (hl : 0 < l) {K : ℝ} {b : Steps} {s : Side} {t y : ℝ} {m : ℕ} {ψ : ℝ → ℝ} (F : Fit l τ (centeredOut (dual K) g) (centeredOut (dual K) g'))
    (pX : Pic (mvS l τ) X ψ) (sX : StrictMonoOn ψ (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1) (h : RealTurn C K b s g X t y m σ) :
    RealTurn C K (mvB l τ b) s g' (X.map (mvS l τ)) (ψ t) (l * y + τ) m σ := by
  obtain ⟨r, S, A, t', h1, h2, h3, h4, h5⟩ := h
  obtain ⟨φ, M⟩ := exists_mvd (τ := τ) hl h3.simple
  have hv := Ioo_subset_Icc_self h3.time
  have F' := F.shift hl (turnAngle s σ m * chi (dual K))
  refine ⟨l * r + τ, S.map (mvS l τ), A.map (mvS l τ), φ t', N67_1Fin.meet_img pX sX M.pic M.strict ht.2 hv.2 h1, N67_1Fin.ahead_img pX sX M.pic M.strict ht.1 hv.1 h2,
    M.spot F' h3, fun hm hl => h4 hm ((M.line hv).1 hl), fun hl => landP_true.1 (M.land F' h3.time h3.real (landP_true.2 (h5 ((M.lands hv).1 hl))))⟩

/-- The turns just before a time are moved. -/
theorem before_mv (hl : 0 < l) {K : ℝ} {b : Steps} {s : Side} {t : ℝ} {m : ℕ} {ψ : ℝ → ℝ} (F : Fit l τ (centeredOut (dual K) g) (centeredOut (dual K) g'))
    (pX : Pic (mvS l τ) X ψ) (sX : StrictMonoOn ψ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (h : Before C K b s g X t m σ) :
    Before C K (mvB l τ b) s g' (X.map (mvS l τ)) (ψ t) m σ := by
  obtain ⟨a, ha, h1⟩ := h
  have hm : max a 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, (max_lt ha ht.1).le.trans ht.2.le⟩
  refine ⟨ψ (max a 0), sX hm (Ioo_subset_Icc_self ht) (max_lt ha ht.1), fun u' hu' _ x' hx' => ?_⟩
  obtain ⟨u, hu, rfl⟩ := pX.surj hm.1 (max_lt ha ht.1).le ht.2.le (Ioo_subset_Icc_self hu')
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hm.1.trans hu.1, hu.2.trans ht.2.le⟩
  have u1 : max a 0 < u := (sX.lt_iff_lt hm hu1).1 hu'.1
  have u2 : u < t := (sX.lt_iff_lt hu1 (Ioo_subset_Icc_self ht)).1 hu'.2
  obtain ⟨x, rfl⟩ := fold_side hl τ x'
  rw [pX.run u hu1, ← mvS_real] at hx'
  exact turn_mv hl F pX sX hu1 (h1 u ⟨(le_max_left _ _).trans_lt u1, u2⟩ ((le_max_right _ _).trans_lt u1) x (mvS_inj hl hx'))

end MoT.Num.N24_8
