import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.S53Dual
import MoT.FullEL
import MoT.ForCut

/-!
# Every embedding, part M: middle, chains and matching in two presentations

`Two γ K K' r r'`: links in both directions. `Two.middle`: the two presentations have the same middle. `Two.cut`: the same chains. `Two.matched`: the same matching.
`two_of_beads`, `two_single`: a decorated wedge in two presentations; a decorated cone in two charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.S16RB MoT.S13R1

variable {γ : ℝ} {V : Window} {n : ℕ}

theorem isMiddle_moveL {r r' : RawChain (Dec V 1)} {B : (Fin 1 → Curve) → Side → Curve} {K K' : Region} {m : RawChain (Dec hWin 1)} (L : Lnk γ r r')
    (hB : L.Cv B) (hV : K' ⊆ onSphere V) (hK : ∀ m, mul (L.a m)⁻¹ '' K = K') (h : IsMiddle γ K B r m) : IsMiddle γ K' B r' m := by
  obtain ⟨d, hd, h1, h2⟩ := h
  refine ⟨moveL L B d, moveL_of L hB hV hK hd, h1, fun k l g b l' h' c' hk hr => ?_⟩
  have hout : d.out k = some (l, g) := by rw [← h1]; simp [forget, RawChain.map, hk]
  obtain ⟨l₀, h₀, c₀, e1, e2, -⟩ := hd.1 _ _ _ hout
  have ho : (r (d.idx k)).isSome := by rw [e1]; rfl
  obtain ⟨l₁, e3⟩ := L.obj ⟨_, ho⟩ l₀ _ e1
  rw [moveL_idx L ho, e3] at hr
  have e4 : mulDec γ (L.a ⟨_, ho⟩) (h₀, c₀) = (h', c') := (Prod.mk.inj (Option.some.inj hr)).2
  obtain ⟨k1, k2⟩ := h2 k l g b _ _ _ hk e1
  refine ⟨k1, ?_⟩
  have hb := inv_ne_zero (L.ne ⟨_, ho⟩)
  rw [moveL_piece L ho, ← show (mulDec γ (L.a ⟨_, ho⟩) (h₀, c₀)).2 = c' from congrArg Prod.snd e4]
  show (b 0).map (mul (L.a ⟨_, ho⟩)⁻¹ ∘ (d.piece k).F) = ((c₀ 0).map (mul (L.a ⟨_, ho⟩)⁻¹)).inBlock (mul (L.a ⟨_, ho⟩)⁻¹ '' (d.piece k).U)
  have hF : ContinuousOn (d.piece k).F (b 0).trace := (e2.2 .left).1.1.2.mono k1.2.2
  rw [inBlock_mv hb, ← k2]
  exact (Lib.N67_1Fin.map_map' hF (continuous_mulSph hb).continuousOn).symm

/-- Links in both directions, with the regions. -/
structure Two (γ : ℝ) (K K' : Region) (r r' : RawChain (Dec V n)) where
  L : Lnk γ r r'
  R : Lnk γ r' r
  hV : K ⊆ onSphere V
  hV' : K' ⊆ onSphere V
  hK : ∀ m, mul (L.a m)⁻¹ '' K = K'
  hK' : ∀ m, mul (R.a m)⁻¹ '' K' = K

namespace Two

section

variable {r r' : RawChain (Dec V n)} {K K' K₁ K₁' : Region} {B B₁ : (Fin n → Curve) → Side → Curve} (T : Two γ K K' r r')

/-- Every list of `r'` is, up to the charts, a list of `r`, and conversely. -/
theorem back (h : T.R.Cv B) {d : CutData} (hd : d.Of γ K' B r') : (moveL T.R B d).Of γ K B r := moveL_of T.R h T.hV T.hK' hd

theorem forth (h : T.L.Cv B) {d : CutData} (hd : d.Of γ K B r) : (moveL T.L B d).Of γ K' B r' := moveL_of T.L h T.hV' T.hK hd

/-- **The chains of the two presentations are the same.** -/
theorem cut (h : T.L.Cv B) (h' : T.R.Cv B) (H : (∃ d : CutData, d.Of γ K B r) ∧ ∀ d : CutData, d.Of γ K B r → cut γ K B r = plainBeads γ d.out) :
    cut γ K' B r' = cut γ K B r ∧ (∃ d : CutData, d.Of γ K' B r') ∧ ∀ d : CutData, d.Of γ K' B r' → MoT.cut γ K' B r' = plainBeads γ d.out := by
  obtain ⟨⟨d, hd⟩, h1⟩ := H
  have hx : ∃ d : CutData, d.Of γ K' B r' := ⟨_, T.forth h hd⟩
  have key : ∀ d : CutData, d.Of γ K' B r' → MoT.cut γ K B r = plainBeads γ d.out := fun d hd => h1 (moveL T.R B d) (T.back h' hd)
  have e : MoT.cut γ K' B r' = MoT.cut γ K B r := by
    rw [key _ hx.choose_spec]
    show (if H : ∃ d : CutData, d.Of γ K' B r' then plainBeads γ H.choose.out else default) = _
    rw [dite_eq_left hx]
  exact ⟨e, hx, fun d hd => by rw [e]; exact key d hd⟩

/-- **Matching in the two presentations.** -/
theorem matched {s t : Side} (T₁ : Two γ K₁ K₁' r r') (hT : T₁.R = T.R) (h : T.R.Cv B) (h₁ : T.R.Cv B₁)
    (hs : ∀ j, (r' j).isSome → B (cvsC r' j) s = B₁ (cvsC r' j) t)
    (H : ∀ d e : CutData, d.Of γ K B r → e.Of γ K₁ B₁ r → Matched γ d s e t) (d e : CutData) (hd : d.Of γ K' B r') (he : e.Of γ K₁' B₁ r') :
    Matched γ d s e t := by
  refine (matched_moveL T.R hd he hs).1 (H _ _ (T.back h hd) ?_)
  rw [← hT] at h₁ ⊢; exact T₁.back h₁ he

end

variable {r r' : RawChain (Dec V 1)} {K K' : Region} {B : (Fin 1 → Curve) → Side → Curve} (T : Two γ K K' r r')

theorem isMiddle (h : T.L.Cv B) (h' : T.R.Cv B) : IsMiddle γ K' B r' = IsMiddle γ K B r := funext fun _ => propext
  ⟨isMiddle_moveL T.R h' T.hV T.hK', isMiddle_moveL T.L h T.hV' T.hK⟩

/-- **The middle is the same list of beads.** -/
theorem middle (h : T.L.Cv B) (h' : T.R.Cv B) : For.middle γ K' B r' = For.middle γ K B r := by unfold For.middle; rw [T.isMiddle h h']

end Two

/-! ## The two cases -/

/-- A link of beads is a link. -/
def Lnk.ofLk {r r' : RawChain (Dec hWin n)} (L : Lk γ r r') : Lnk γ r r' :=
  ⟨L.e, fun m => (L.a m : ℂ), fun m => Complex.ofReal_ne_zero.2 (L.pos m).ne', fun m => conf_mul_half (L.pos m), L.obj, L.ord⟩

theorem two_of_beads {r r' : RawChain (Dec hWin n)} (h : beads γ r' = beads γ r) :
    ∃ T : Two γ half half r r', (∀ m, ∃ a : ℝ, 0 < a ∧ T.L.a m = a) ∧ ∀ m, ∃ a : ℝ, 0 < a ∧ T.R.a m = a := by
  obtain ⟨L⟩ := exists_lk h.symm
  obtain ⟨R⟩ := exists_lk h
  exact ⟨⟨.ofLk L, .ofLk R, Subset.rfl, Subset.rfl, fun m => half_inv (L.pos m), fun m => half_inv (R.pos m)⟩, fun m => ⟨_, L.pos m, rfl⟩,
    fun m => ⟨_, R.pos m, rfl⟩⟩

theorem lab_single {p p' : Dec V n} (i : ℕ) : lab (RawChain.single p) i = lab (RawChain.single p') i := by
  by_cases hi : i = 0 <;> simp [lab, RawChain.single, hi]

/-- The chain of one surface in two charts. -/
def Lnk.single {p p' : Dec ⊤ n} {a : ℂ} (ha : a ≠ 0) (h : p' = mulDec γ a p) : Lnk γ (RawChain.single p) (RawChain.single p') where
  e := Equiv.subtypeEquivRight fun m => by unfold RawChain.single; split_ifs <;> simp
  a _ := a
  ne _ := ha
  conf _ := conf_mul_plane ha
  obj m l x hx := by
    obtain ⟨h1, h2⟩ := S13C0.single_eq hx
    obtain ⟨rfl⟩ := h2
    refine ⟨0, ?_⟩
    show RawChain.single p' m.1 = _
    rw [h1, h]; rfl
  ord m k := by rw [lab_single (p := p) (p' := p')]; rw [lab_single (p := p) (p' := p')]; exact Iff.rfl

theorem mulDec_inv {p : Dec ⊤ n} {a : ℂ} (ha : a ≠ 0) : p = mulDec γ a⁻¹ (mulDec γ a p) := by
  rw [mulDec_mul γ ha (inv_ne_zero ha) (conf_mul_plane ha) (conf_mul_plane (inv_ne_zero ha)), mul_inv_cancel₀ ha, mulDec_one]

/-- One cone in two charts. -/
def Two.single {p : Dec ⊤ n} {a : ℂ} (ha : a ≠ 0) {K : Region} (hK : K ⊆ planeRegion) :
    Two γ K (mul a⁻¹ '' K) (RawChain.single p) (RawChain.single (mulDec γ a p)) where
  L := .single ha rfl
  R := .single (inv_ne_zero ha) (mulDec_inv ha)
  hV := hK
  hV' := (image_mono hK).trans (plane_mul (inv_ne_zero ha)).subset
  hK _ := rfl
  hK' _ := by
    show mul a⁻¹⁻¹ '' (mul a⁻¹ '' K) = K
    have := im_cancel (inv_ne_zero (inv_ne_zero ha)) K
    simpa only [inv_inv] using this

end MoT.Full
