import IGBlueprint.Lib.N72_9FinTch
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N8_2ArcCloseSet
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.S13R1I
import MoT.S15O3D
import MoT.S08HB
import MoT.Anc15Def

/-!
# Supplement to items 1.2 to 1.5, part 1: the welding clauses of 1.4 in another embedding (deterministic)

Two lists of beads which present the same ordered chain of decorated surfaces differ by a bijection of the beads which keeps the order and by a
dilation of each bead (`S13R1.Lk`). The lengths along the banks are the same. `weld_back`, `field_back`: clauses 3 and 4 of `item_1_4` go over
from the one list to the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk13 MoT.S16RB MoT.S13R1
open scoped NNReal ENNReal Real Classical

namespace MoT.Items.Sup

variable {γ : ℝ}

/-! ## Maps `z ↦ b z` -/

theorem unif_mul {b : ℂ} (hb : b ≠ 0) {F : SphereMap} {V U : Region} (h : IsUniformization F V U) : IsUniformization (mul b ∘ F) V (mul b '' U) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc := continuous_mulSph hb
  refine ⟨h1, ⟨(mulHomeo hb).isOpenMap _ h2.1, h2.2.image _ hc.continuousOn⟩, ((mul_inj hb).injOn.bijOn_image).comp h3, hc.comp_continuousOn h4,
    fun z hz hne => ?_⟩
  have h7 : F (pt z) ≠ pole := fun e => hne (by show mul b (F (pt z)) = pole; rw [e]; rfl)
  rw [show localCoord (mul b ∘ F) = fun w => b * localCoord F w from funext (localCoord_mul b F)]
  exact (h5 z hz h7).const_mul b

theorem dil_mul (x y : ℝ) (p : Sph) : dilation x (mul (y : ℂ) p) = dilation (x * y) p := by
  have := mul_mul (x : ℂ) (y : ℂ) p
  rwa [← Complex.ofReal_mul] at this

theorem mul_cl {x : ℝ} (hx : 0 < x) {p : Sph} (hp : p ∈ closure half) : mul (x : ℂ) p ∈ closure half := by
  have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have e := (mulHomeo h0).image_closure half
  rw [show ⇑(mulHomeo h0) '' half = half from half_mul hx] at e
  exact e ▸ mem_image_of_mem _ hp

theorem mul_fr {x : ℝ} (hx : 0 < x) {p : Sph} (hp : p ∈ frontier half) : mul (x : ℂ) p ∈ frontier half := by
  have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have e := (mulHomeo h0).image_frontier half
  rw [show ⇑(mulHomeo h0) '' half = half from half_mul hx] at e
  exact e ▸ mem_image_of_mem _ hp

/-! ## The welding of two chains -/

/-- Other labels of the target disks, and a dilation in each. -/
theorem relabel {e : Side → RawChain HField} {I I' : Set ℕ} {a b a' b' : ℕ → ℝ≥0∞} {t t' : Side → ℕ → ℕ} {p p' : ℕ → ℝ≥0∞ → Sph}
    {G G' : Side → ℕ → SphereMap} (H : LenRealization γ e I' a' b' t' p' G') (σ : ℕ → ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (hσ : BijOn σ I I')
    (ha : ∀ i ∈ I, a i = a' (σ i)) (hb : ∀ i ∈ I, b i = b' (σ i)) (ht : ∀ s m, (e s m).isSome → t s m ∈ I ∧ t' s m = σ (t s m))
    (hp : ∀ i ∈ I, p i = mul (x i : ℂ) ∘ p' (σ i)) (hG : ∀ s m, (e s m).isSome → G s m = mul (x (t s m) : ℂ) ∘ G' s m) :
    LenRealization γ e I a b t p G := by
  have h0 : ∀ i, (x i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hx i).ne'
  have hc : ∀ i, Continuous (mul (x i : ℂ)) := fun i => continuous_mulSph (h0 i)
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun s m h => (ht s m h).1, fun i hi => ?_, fun s m y h hy => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun s m h => ?_, fun s m s' m' h h' htt hGG => ?_, fun i hi => ?_, fun s m y h hy => ?_⟩
  · rw [ha i hi, hb i hi]; exact H.lt _ (hσ.mapsTo hi)
  · show Disjoint (Ioo _ _) (Ioo _ _)
    rw [ha i hi, hb i hi, ha j hj, hb j hj]
    exact H.disj (hσ.mapsTo hi) (hσ.mapsTo hj) fun h => hij (hσ.injOn hi hj h)
  · obtain ⟨s, m, h1, h2⟩ := H.onto _ (hσ.mapsTo hi)
    exact ⟨s, m, h1, hσ.injOn (ht s m h1).1 hi ((ht s m h1).2.symm.trans h2)⟩
  · have := H.arc s m y h hy
    rwa [(ht s m h).2, ← ha _ (ht s m h).1, ← hb _ (ht s m h).1] at this
  · rw [ha i hi, hb i hi, hp i hi]; exact (hc i).comp_continuousOn (H.cont _ (hσ.mapsTo hi))
  · rw [ha i hi, hp i hi, Function.comp, H.start _ (hσ.mapsTo hi)]; exact mul_zero' _
  · rw [hb i hi, hp i hi, Function.comp, H.finish _ (hσ.mapsTo hi)]; rfl
  · rw [ha i hi, hb i hi, hp i hi]; exact fun y hy => mul_cl (hx i) (H.inside _ (hσ.mapsTo hi) hy)
  · obtain ⟨hi, h2⟩ := ht s m h
    obtain ⟨U, h3, h4⟩ := H.conf s m h
    refine ⟨mul (x (t s m) : ℂ) '' U, ?_, by rw [hG s m h]; exact unif_mul (h0 _) h4⟩
    have h5 := isComp_mul (h0 (t s m)) h3
    rwa [mul_sdiff (h0 _), half_mul (hx _), h2, ← ha _ hi, ← hb _ hi, ← image_comp, ← hp _ hi] at h5
  · refine H.distinct s m s' m' h h' (by rw [(ht s m h).2, (ht s' m' h').2, htt]) ?_
    rw [hG s m h, hG s' m' h', image_comp, image_comp, htt] at hGG
    exact (mul_inj (h0 _)).image_injective hGG
  · obtain ⟨T, h1, h2, h3⟩ := H.land _ (hσ.mapsTo hi)
    rw [← ha i hi, ← hb i hi] at h1 h2
    refine ⟨T, h1, h2, fun s m y h hti hy hT => ?_⟩
    have h4 := h3 s m y h (by rw [(ht s m h).2, hti]) hy hT
    rw [hG s m h, hp i hi, hti]
    exact ((hc i).tendsto _).comp h4
  · obtain ⟨q, h1, h2⟩ := H.outer s m y h hy
    exact ⟨_, mul_fr (hx (t s m)) h1, by rw [hG s m h]; exact ((hc _).tendsto _).comp h2⟩

/-- Clause 3 of `item_1_4` for the list `d` of the pieces of `r`. -/
def Welds (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop :=
  ∃ (ℓ : ℕ → ℝ → ℝ≥0∞) (p₀ : ℕ → ℝ≥0∞ → Sph), Anc.InterfaceClock γ r d ℓ ∧
    (∀ i l h c, r i = some (l, h, c) → ∀ u ∈ unitInterval, p₀ i (ℓ i u) = (c 0).run u) ∧
    Anc.LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx) p₀
      (fun s m => ((d s).piece m).F) ∧
    ∀ I a b t p G, Anc.LenRealization γ (fun s => (d s).out) I a b t p G →
      ∃ e : ℕ → ℕ, BijOn e I {i | (r i).isSome} ∧ (∀ s m, ((d s).out m).isSome → e (t s m) = (d s).idx m) ∧
        ∀ i ∈ I, a i = ℓ (e i) 0 ∧ b i = ℓ (e i) 1 ∧ ∃ x : ℝ, 0 < x ∧
          (∀ l h c, r (e i) = some (l, h, c) → ∀ u ∈ unitInterval, p i (ℓ (e i) u) = dilation x ((c 0).run u)) ∧
          ∀ s m, ((d s).out m).isSome → t s m = i → EqOn (G s m) (dilation x ∘ ((d s).piece m).F) half

variable {r r' : RawChain (Dec hWin 1)}

/-- The bead of `r'` for the bead `i` of `r`, and the dilation. -/
def sg (K : Lk γ r r') (i : ℕ) : ℕ := if h : (r i).isSome then (K.e ⟨i, h⟩).1 else 0
def fac (K : Lk γ r r') (i : ℕ) : ℝ := if h : (r i).isSome then K.a ⟨i, h⟩ else 1

theorem sg_eq (K : Lk γ r r') {i : ℕ} (h : (r i).isSome) : sg K i = (K.e ⟨i, h⟩).1 := dite_eq_left h
theorem fac_eq (K : Lk γ r r') {i : ℕ} (h : (r i).isSome) : fac K i = K.a ⟨i, h⟩ := dite_eq_left h

theorem fac_pos (K : Lk γ r r') (i : ℕ) : 0 < fac K i := by
  unfold fac; split_ifs with h
  exacts [K.pos _, one_pos]

theorem sg_bij (K : Lk γ r r') : BijOn (sg K) {i | (r i).isSome} {i | (r' i).isSome} := by
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun j hj => ?_⟩
  · rw [sg_eq K hi]; exact (K.e _).2
  · rw [sg_eq K hi, sg_eq K hj] at e
    exact congrArg Subtype.val (K.e.injective (Subtype.ext e))
  · obtain ⟨k, hk⟩ := K.e.surjective ⟨j, hj⟩
    exact ⟨k.1, k.2, by rw [sg_eq K k.2]; exact congrArg Subtype.val hk⟩

/-- The new clock of the curve in the bead `i`. -/
def ck (K : Lk γ r r') (i : ℕ) : ℝ ≃o ℝ := tm (fac K i) (cvs r i 0)

theorem ck_moved (K : Lk γ r r') (i : ℕ) : Moved (fac K i : ℂ)⁻¹ (ck K i) (cvs r i 0) ((cvs r i 0).map (mul (fac K i : ℂ)⁻¹)) := tm_moved (fac_pos K i) _

theorem obj_at (K : Lk γ r r') {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (e : r i = some (l, h, c)) :
    ∃ l', r' (sg K i) = some (l', chg γ hWin (mulChart (fac K i : ℂ)) h, fun j => (c j).map (mul (fac K i : ℂ)⁻¹)) := by
  have hi : (r i).isSome := by rw [e]; rfl
  obtain ⟨l', h1⟩ := K.obj ⟨i, hi⟩ l _ e
  exact ⟨l', by rw [sg_eq K hi, fac_eq K hi]; exact h1⟩

theorem inner_wall (s : Side) (c : Fin 1 → Curve) : walls (sideOf s) c s.opp = c 0 := by cases s <;> rfl

/-- **The welding clause goes over to the other list.** -/
theorem weld_back (K : Lk γ r r') {d : Side → CutData} (hd : IsCut γ r d) (H : Welds γ r' (moveSides K d)) : Welds γ r d := by
  obtain ⟨ℓ, p₀, ⟨c1, c2⟩, hrun, R, U⟩ := H
  have hocc : ∀ {s m}, ((d s).out m).isSome → (r ((d s).idx m)).isSome := fun {s m} h => occ_of (hd s) h
  have hidx : ∀ {s m}, ((d s).out m).isSome → (moveSides K d s).idx m = sg K ((d s).idx m) := fun h => by
    rw [sg_eq K (hocc h)]; exact moveCut_idx K (hocc h)
  have hpc : ∀ {s m}, ((d s).out m).isSome →
      (moveSides K d s).piece m = movePc (fac K ((d s).idx m)) (walls (sideOf s) (cvs r ((d s).idx m))) ((d s).piece m) := fun h => by
    rw [fac_eq K (hocc h)]; exact moveCut_piece K (hocc h)
  have hn : ∀ i, (fac K i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (fac_pos K i).ne'
  have ends : ∀ i, ck K i 0 = 0 ∧ ck K i 1 = 1 := fun i => ⟨(ck_moved K i).zero, (ck_moved K i).one⟩
  have hu : ∀ {i u}, u ∈ unitInterval → ck K i u ∈ unitInterval := fun h => (ck_moved K _).mem_Icc.2 h
  have run' : ∀ {i l h c}, r i = some (l, h, c) → ∀ u, ((c 0).map (mul (fac K i : ℂ)⁻¹)).run (ck K i u) = mul (fac K i : ℂ)⁻¹ ((c 0).run u) :=
    fun {i l h c} e u => by have := (ck_moved K i).run u; rwa [cvs_eq e] at this
  refine ⟨fun i u => ℓ (sg K i) (ck K i u), fun i => mul (fac K i : ℂ) ∘ p₀ (sg K i), ⟨fun i hi => ?_, fun s m x hm hx => ?_⟩, fun i l h c e u u0 => ?_, ?_,
    fun I a b t p G hR => ?_⟩
  · obtain ⟨m1, m2⟩ := c1 _ ((sg_bij K).mapsTo hi)
    exact ⟨fun u h v h' huv => m1 (hu h) (hu h') ((ck K i).strictMono huv), m2.comp (ck K i).continuous.continuousOn fun u h => hu h⟩
  · have h1 := c2 s m x hm hx
    rw [hidx hm, hpc hm] at h1
    change ℓ _ (tm _ (walls (sideOf s) _ s.opp) _) = _ at h1
    rw [inner_wall] at h1
    exact h1
  · obtain ⟨l', e'⟩ := obj_at K e
    show mul _ (p₀ _ (ℓ _ (ck K i u))) = _
    rw [hrun _ _ _ _ e' _ (hu u0), run' e, mul_inv_right (hn i)]
  · refine relabel R (sg K) (fac K) (fac_pos K) (sg_bij K) (fun i _ => ?_) (fun i _ => ?_) (fun s m hm => ⟨hocc hm, hidx hm⟩) (fun i _ => rfl) fun s m hm => ?_
    · show ℓ _ (ck K i 0) = _; rw [(ends i).1]
    · show ℓ _ (ck K i 1) = _; rw [(ends i).2]
    · rw [hpc hm]
      exact funext fun q => (mul_inv_right (hn _) _).symm
  · obtain ⟨e, b1, b2, b3⟩ := U I a b t p G hR
    have hE : ∀ i ∈ I, ∃ j, (r j).isSome ∧ sg K j = e i := fun i hi => (sg_bij K).surjOn (b1.mapsTo hi)
    choose! E E1 E2 using hE
    have key : ∀ s m, ((d s).out m).isSome → E (t s m) = (d s).idx m := fun s m hm => by
      have hi := hR.into s m hm
      exact (sg_bij K).injOn (E1 _ hi) (hocc hm) (by rw [E2 _ hi, b2 s m hm, hidx hm])
    refine ⟨E, ⟨fun i hi => E1 i hi, fun i hi j hj hij => b1.injOn hi hj (by rw [← E2 i hi, ← E2 j hj, hij]), fun j hj => ?_⟩, key, fun i hi => ?_⟩
    · obtain ⟨i, hi, h1⟩ := b1.surjOn ((sg_bij K).mapsTo hj)
      exact ⟨i, hi, (sg_bij K).injOn (E1 i hi) hj (by rw [E2 i hi, h1])⟩
    · obtain ⟨a1, a2, x, hx, a3, a4⟩ := b3 i hi
      refine ⟨?_, ?_, x * (fac K (E i))⁻¹, mul_pos hx (inv_pos.2 (fac_pos K _)), fun l h c hc u u0 => ?_, fun s m hm ht q hq => ?_⟩
      · show _ = ℓ (sg K (E i)) (ck K (E i) 0); rw [(ends _).1, E2 i hi, a1]
      · show _ = ℓ (sg K (E i)) (ck K (E i) 1); rw [(ends _).2, E2 i hi, a2]
      · obtain ⟨l', e'⟩ := obj_at K hc
        show p i (ℓ (sg K (E i)) (ck K (E i) u)) = _
        rw [E2 i hi] at e' ⊢
        rw [a3 _ _ _ e' _ (hu u0), run' hc, ← Complex.ofReal_inv, dil_mul]
      · rw [a4 s m hm ht hq, hpc hm, ← key s m hm, ht]
        show dilation x (mul (fac K (E i) : ℂ)⁻¹ _) = _
        rw [← Complex.ofReal_inv, dil_mul]; rfl

/-! ## The field -/

theorem win_pre {a : ℂ} (ha : a ≠ 0) {A A' : Set ℂ} (h : A' = (fun z => a * z) ⁻¹' A) : Conf (mulChart a) (win A') (win A) := by
  refine ⟨(differentiable_id.const_mul a).differentiableOn, (mul_right_injective₀ ha).injOn, fun z hz => ?_⟩
  have e : interior A' = (fun z => a * z) ⁻¹' interior A := by rw [h]; exact ((Homeomorph.mulLeft₀ a ha).preimage_interior A).symm
  exact (show z ∈ (fun z => a * z) ⁻¹' interior A from e ▸ hz)

/-- **The field is determined by its restriction**: from the chart `z ↦ a z` back to the old one. -/
theorem unique_back {U : Window} {a : ℂ} (ha : a ≠ 0) (hc : Conf (mulChart a) U U) (hc' : Conf (mulChart a⁻¹) U U) {A A' : Set ℂ}
    (hA : A' = (fun z => a * z) ⁻¹' A) (hU : win A ≤ U) (hU' : win A' ≤ U) {h : Fld U}
    (H : ∀ k, NegSobolev (1 / 8) k → restrictField (win A') k = restrictField (win A') (chg γ U (mulChart a) h) → k = chg γ U (mulChart a) h) :
    ∀ k, NegSobolev (1 / 8) k → restrictField (win A) k = restrictField (win A) h → k = h := by
  intro k hk e
  have hw := win_pre ha hA
  have back : ∀ f : Fld U, chg γ U (mulChart a⁻¹) (chg γ U (mulChart a) f) = f := fun f => by
    rw [chg_comp γ hc hc', show mulChart a ∘ mulChart a⁻¹ = id from funext fun z => mul_inv_cancel_left₀ ha z, S03S2.chg_incl γ le_rfl, S08H.rest_self]
  have h1 := H _ (S15O3.chg_neg γ hc (by norm_num) (by norm_num) hk) (by
    rw [S03S2.rest_chg γ hc hU', S03S2.rest_chg γ hc hU', ← S03S2.chg_rest γ hw hU, e, S03S2.chg_rest γ hw hU])
  rw [← back k, h1, back h]

end MoT.Items.Sup
