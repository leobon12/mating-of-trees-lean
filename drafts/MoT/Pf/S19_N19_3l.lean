import MoT.SfcCone
import MoT.SfcSides
import MoT.Pf.S19_N1f
import MoT.Pf.S19_N1a
import MoT.Pf.S17_N17_3
import MoT.Pf.S18_N7
import IGBlueprint.Lib.SphereTopology

/-!
# 19.N19.3: the fields of the blocks of a half are the chain of the root walls

At time `0` the blocks of a half, listed by `IsHalf`, are the pieces of the plane cut along the two root walks. This
file identifies the ordered chain of their fields with `halfChain`, from three facts: the pieces are the components
of the open half (19.N19.1), the order of the banks is the order in which the outward curve opens the blocks
(19.N19.3), and the chart of a block is the chart of its piece composed with a dilation (19.N19.8).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_3

open MoT.Anc MoT.S19

/-- A chart of a component composed with a dilation on the closed half-plane gives the same surface. -/
theorem bead_of_chart {γ : ℝ} (h : PlaneField) {f F : SphereMap} {U : Region} {x y : Sph}
    (hF : ChordChart F U x y) (hU : U ⊆ planeRegion) {a : ℝ} (ha : 0 < a)
    (hf : EqOn f (F ∘ dilation a) (closure half)) :
    Bead.of γ (chg γ hWin (localCoord f) h) = Bead.of γ (chg γ hWin (localCoord F) h) := by
  obtain ⟨-, hdf, hinj⟩ := MoT.Pf.S19_N1.chart_coord hF hU
  have hconf : Conf (localCoord F) hWin ⊤ := ⟨hdf, hinj, fun _ _ => trivial⟩
  have hmul := MoT.conf_mul_half ha
  have hco : ∀ z ∈ QuantumZipper.H, localCoord f z = (localCoord F ∘ mulChart (a : ℂ)) z := by
    intro z hz
    have h1 : f (pt z) = F (dilation a (pt z)) := hf (subset_closure ⟨z, hz, rfl⟩)
    show value (f (pt z)) = value (F (pt ((a : ℂ) * z)))
    rw [h1]
    rfl
  have key : chg γ hWin (localCoord f) h = chg γ hWin (mulChart (a : ℂ)) (chg γ hWin (localCoord F) h) := by
    rw [chg_comp γ hconf hmul]
    have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h (fun z hz => hco z hz) fun z hz => ?_
    have : localCoord f =ᶠ[𝓝 z] (localCoord F ∘ mulChart (a : ℂ)) :=
      eventually_of_mem (hHo.mem_nhds hz) fun w hw => hco w hw
    simp only [corr, this.deriv_eq]
  refine (Quot.sound ⟨a, ha, ?_⟩).symm
  exact Prod.ext key (funext fun i => i.elim0)

/-- A half has a list of its pieces, once its components are listed and are pieces. -/
theorem halfCut_of_listing {γ : ℝ} {h : PlaneField} {η : Contour}
    (hA : ∀ e : Side, ∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔
      ∃ p, IsPiece planeRegion (halfWalls e (rootWalls γ h η).2) p ∧ p.U = U)
    (e : Side) (V : ℕ → Region) (occ : ℕ → Prop) (hcomp : ∀ n, occ n → IsComp (onSphere (win (halfImage η 0 e))) (V n))
    (huniq : ∀ U, IsComp (onSphere (win (halfImage η 0 e))) U → ∃! n, occ n ∧ V n = U) :
    ∃ d : CutData, IsHalfCut γ (rootWalls γ h η) e d := by
  set q := rootWalls γ h η with hq
  have h0 : RawChain.single q 0 = some (0, q.1, q.2) := rfl
  have hpiece : ∀ n, ∃ P : Piece, occ n → IsPiece planeRegion (halfWalls e q.2) P ∧ P.U = V n := by
    intro n
    by_cases hn : occ n
    · obtain ⟨P, hP⟩ := (hA e (V n)).1 (hcomp n hn)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨default, fun hn' => absurd hn' hn⟩
  choose pc hpc using hpiece
  -- a list of the pieces, indexed like the components
  set d0 : CutData := ⟨fun _ => 0, pc, fun n => if occ n then
    some ((pc n).a .left, chg γ hWin (localCoord (pc n).F) q.1) else none⟩ with hd0
  have hocc : ∀ n, (d0.out n).isSome → occ n := by
    intro n hn
    by_contra hc
    have : d0.out n = none := by simp [hd0, hc]
    rw [this] at hn
    exact Bool.false_ne_true hn
  have hout : ∀ n, occ n → d0.out n = some ((pc n).a .left, chg γ hWin (localCoord (pc n).F) q.1) := by
    intro n hn
    simp [hd0, hn]
  refine ⟨d0, ?_, ?_, ?_, ?_⟩
  · intro m l' g hm
    have hn := hocc m (by rw [hm]; rfl)
    rw [hout m hn] at hm
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    exact ⟨0, q.1, q.2, h0, (hpc m hn).1, rfl⟩
  · intro m m' hm hm' _ hU
    have hn := hocc m hm
    have hn' := hocc m' hm'
    have hUV : V m = V m' := ((hpc m hn).2.symm.trans hU).trans (hpc m' hn').2
    exact (huniq _ (hcomp m hn)).unique ⟨hn, rfl⟩ ⟨hn', hUV.symm⟩
  · intro i l h1 c hi p hp
    unfold RawChain.single at hi
    split_ifs at hi with h2
    obtain rfl : c = q.2 := (congrArg Prod.snd (Prod.mk.inj (Option.some.inj hi)).2).symm
    obtain ⟨n, hn, -⟩ := huniq p.U ((hA e p.U).2 ⟨p, hp, rfl⟩)
    refine ⟨n, by rw [hout n hn.1]; rfl, h2.symm, ?_⟩
    exact (hpc n hn.1).2.trans hn.2
  · intro m m' hm hm'
    have h1 : lab d0.out m = (pc m).a .left := by simp [lab, hout m (hocc m hm)]
    have h2 : lab d0.out m' = (pc m').a .left := by simp [lab, hout m' (hocc m' hm')]
    rw [h1, h2]
    exact ⟨fun hlt => Or.inr ⟨rfl, hlt⟩, fun hlt => hlt.elim (fun h => absurd h (lt_irrefl _)) And.right⟩

/-- The components of an open subset of the plane, as a list. -/
theorem exists_listing {W : Region} (hW : IsOpen W) (hsub : W ⊆ range pt) :
    ∃ (V : ℕ → Region) (occ : ℕ → Prop), (∀ n, occ n → IsComp W (V n)) ∧
      ∀ U, IsComp W U → ∃! n, occ n ∧ V n = U := by
  set d := TopologicalSpace.denseSeq ℂ with hd
  set V : ℕ → Region := fun k => connectedComponentIn W (pt (d k)) with hV
  refine ⟨V, fun k => pt (d k) ∈ W ∧ ∀ j < k, pt (d j) ∈ W → V j ≠ V k, fun k hk => ⟨_, hk.1, rfl⟩, ?_⟩
  rintro U ⟨z, hz, rfl⟩
  set U := connectedComponentIn W z with hU
  -- `U` contains a point of the dense sequence
  have hex : ∃ k, pt (d k) ∈ W ∧ V k = U := by
    have ho : IsOpen (pt ⁻¹' U) := (hW.connectedComponentIn).preimage OnePoint.continuous_coe
    have hne : (pt ⁻¹' U).Nonempty := by
      obtain ⟨w, hw⟩ := hsub hz
      exact ⟨w, by rw [mem_preimage, hw]; exact mem_connectedComponentIn hz⟩
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ho hne
    exact ⟨k, connectedComponentIn_subset _ _ hk, (connectedComponentIn_eq hk).symm⟩
  refine ⟨Nat.find hex, ⟨⟨(Nat.find_spec hex).1, fun j hj hjW hjV => ?_⟩, (Nat.find_spec hex).2⟩, ?_⟩
  · exact Nat.find_min hex hj ⟨hjW, hjV.trans (Nat.find_spec hex).2⟩
  · rintro k ⟨⟨hkW, hkmin⟩, hkU⟩
    refine le_antisymm ?_ (Nat.find_min' hex ⟨hkW, hkU⟩)
    by_contra hlt
    exact hkmin _ (not_le.1 hlt) (Nat.find_spec hex).1 ((Nat.find_spec hex).2.trans hkU.symm)

/-- **The fields of the blocks of a half at time `0`**, from the three facts on the blocks of one contour. -/
theorem halfFields_det {γ : ℝ} {h : PlaneField} {η : Contour}
    (hA : ∀ e : Side, ∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔
      ∃ p, IsPiece planeRegion (halfWalls e (rootWalls γ h η).2) p ∧ p.U = U)
    (hO : ∀ (e : Side) (p p' : Piece),
      IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
      IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p' →
      IsComp (onSphere (win (halfImage η 0 e))) p.U → IsComp (onSphere (win (halfImage η 0 e))) p'.U →
      p.U ≠ p'.U →
      (p.a .left < p'.a .left ↔ (outward η 0 e).firstIn p.U < (outward η 0 e).firstIn p'.U))
    (hM : ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
      IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
      IsComp (onSphere (win (halfImage η 0 e))) p.U →
      ((∃ x y, ChordChart f p.U x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧
        b.map f = (outward η 0 e).inBlock p.U) →
      ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half))
    (e : Side) (r : RawChain (Dec hWin 1)) (hr : IsHalf γ h η 0 e r) :
    plainBeads γ (forget r) = halfChain γ e (rootWalls γ h η) := by
  obtain ⟨V, hV, huniq⟩ := hr
  set q := rootWalls γ h η with hq
  have hw : halfWalls e q.2 = fun s => walk (γ ^ 2) η 0 (e.select s.opp s) := by
    funext s; cases e <;> cases s <;> rfl
  have hsingle : ∀ i l h0 c, RawChain.single q i = some (l, h0, c) → i = 0 ∧ h0 = q.1 ∧ c = q.2 := by
    intro i l h0 c hi
    unfold RawChain.single at hi
    split_ifs at hi with h1
    have h2 : q = (h0, c) := (Prod.mk.inj (Option.some.inj hi)).2
    exact ⟨h1, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
  have h0 : RawChain.single q 0 = some (0, q.1, q.2) := rfl
  -- the block of an occupied entry
  have hcomp : ∀ n, (r n).isSome → IsComp (onSphere (win (halfImage η 0 e))) (V n) := by
    intro n hn
    obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
    exact (hV n l p hp).1
  have hpiece : ∀ n, ∃ P : Piece, (r n).isSome →
      IsPiece planeRegion (halfWalls e q.2) P ∧ P.U = V n := by
    intro n
    by_cases hn : (r n).isSome
    · obtain ⟨P, hP⟩ := (hA e (V n)).1 (hcomp n hn)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨default, fun hn' => absurd hn' hn⟩
  choose pc hpc using hpiece
  have H : ∃ d : CutData, d.Of γ planeRegion (halfWalls e) (RawChain.single q) :=
    halfCut_of_listing hA e V (fun n => (r n).isSome) hcomp huniq
  -- every list of the pieces gives the chain of `r`
  have key : ∀ d : CutData, d.Of γ planeRegion (halfWalls e) (RawChain.single q) →
      plainBeads γ (forget r) = plainBeads γ d.out := by
    intro d hd
    have hdp : ∀ m, (d.out m).isSome → d.idx m = 0 ∧ IsPiece planeRegion (halfWalls e q.2) (d.piece m) ∧
        fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) q.1 := by
      intro m hm
      obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨l, h1, c, hi, hp, hgc⟩ := hd.1 m l' g hg
      obtain ⟨hi0, hh1, rfl⟩ := hsingle _ l h1 c hi
      refine ⟨hi0, hp, ?_⟩
      simp only [fieldAt, hg]
      exact hgc.trans (by rw [hh1])
    have hdcomp : ∀ m, (d.out m).isSome → IsComp (onSphere (win (halfImage η 0 e))) (d.piece m).U :=
      fun m hm => (hA e _).2 ⟨_, (hdp m hm).2.1, rfl⟩
    have hsd : ∀ m, ((d.out.map (Bead.of γ)) m).isSome = (d.out m).isSome := fun m => by simp [RawChain.map]
    have hsr : ∀ n, (((forget r).map (Bead.of γ)) n).isSome = (r n).isSome := fun n => by
      simp [RawChain.map, forget]
    have F : ∀ m : {m // ((d.out.map (Bead.of γ)) m).isSome}, ∃ n, (r n).isSome ∧ V n = (d.piece m.1).U :=
      fun m => (huniq _ (hdcomp m.1 (hsd m.1 ▸ m.2))).exists
    have G : ∀ n : {n // (((forget r).map (Bead.of γ)) n).isSome},
        ∃ m, (d.out m).isSome ∧ d.idx m = 0 ∧ (d.piece m).U = V n.1 := fun n => by
      have hn : (r n.1).isSome := hsr n.1 ▸ n.2
      obtain ⟨m, hm, hi, hU⟩ := hd.2.2.1 0 0 q.1 q.2 h0 (pc n.1) (hpc n.1 hn).1
      exact ⟨m, hm, hi, hU.trans (hpc n.1 hn).2⟩
    let f : {m // ((d.out.map (Bead.of γ)) m).isSome} → {n // (((forget r).map (Bead.of γ)) n).isSome} :=
      fun m => ⟨(F m).choose, hsr _ ▸ (F m).choose_spec.1⟩
    let g : {n // (((forget r).map (Bead.of γ)) n).isSome} → {m // ((d.out.map (Bead.of γ)) m).isSome} :=
      fun n => ⟨(G n).choose, hsd _ ▸ (G n).choose_spec.1⟩
    have hfU : ∀ m, V (f m).1 = (d.piece m.1).U := fun m => (F m).choose_spec.2
    have hgU : ∀ n, (d.piece (g n).1).U = V n.1 := fun n => (G n).choose_spec.2.2
    have gf : ∀ m, g (f m) = m := fun m => by
      refine Subtype.ext (hd.2.1 _ _ (hsd _ ▸ (g (f m)).2) (hsd _ ▸ m.2) ?_ ?_)
      · exact ((hdp _ (hsd _ ▸ (g (f m)).2)).1).trans ((hdp _ (hsd _ ▸ m.2)).1).symm
      · exact (hgU (f m)).trans (hfU m)
    have fg : ∀ n, f (g n) = n := fun n => by
      have hn : (r n.1).isSome := hsr n.1 ▸ n.2
      have h1 : (r (f (g n)).1).isSome := hsr _ ▸ (f (g n)).2
      exact Subtype.ext ((huniq _ (hcomp n.1 hn)).unique ⟨h1, (hfU (g n)).trans (hgU n)⟩ ⟨hn, rfl⟩)
    have hget : ∀ (s : RawChain HField) (k : ℕ) (hk : ((s.map (Bead.of γ)) k).isSome),
        ((s.map (Bead.of γ)) k).get hk = (lab s k, Bead.of γ (fieldAt s k)) := by
      intro s k hk
      have hk' : (s k).isSome := by simpa [RawChain.map] using hk
      obtain ⟨⟨l1, x⟩, hx⟩ := Option.isSome_iff_exists.1 hk'
      refine Option.get_of_eq_some hk ?_
      simp [RawChain.map, lab, fieldAt, hx]
    -- the entry of `r` which corresponds to an entry of the list
    have hentry : ∀ m, ∃ l p, r (f m).1 = some (l, p) ∧ l = (outward η 0 e).firstIn (d.piece m.1).U ∧
        IsBlock γ h (outward η 0 e) (d.piece m.1).U p := fun m => by
      have h1 : (r (f m).1).isSome := hsr _ ▸ (f m).2
      obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 h1
      obtain ⟨-, hl, hb⟩ := hV _ l p hp
      rw [hfU m] at hl hb
      exact ⟨l, p, hp, hl, hb⟩
    have hlabr : ∀ m, lab (forget r) (f m).1 = (outward η 0 e).firstIn (d.piece m.1).U := fun m => by
      obtain ⟨l, p, hp, hl, -⟩ := hentry m
      simp [lab, forget, RawChain.map, hp, hl]
    have hobj : ∀ m, Bead.of γ (fieldAt d.out m.1) = Bead.of γ (fieldAt (forget r) (f m).1) := fun m => by
      have hm : (d.out m.1).isSome := hsd _ ▸ m.2
      obtain ⟨-, hp, hg⟩ := hdp _ hm
      obtain ⟨l, p, hr', -, fc, x, y, hfc, h1, h2, h3, h4, h5⟩ := hentry m
      obtain ⟨a, ha, heq⟩ := hM e (d.piece m.1) fc (p.2 0) (hw ▸ hp) (hdcomp _ hm)
        ⟨⟨x, y, hfc⟩, h2, h3, h4, h5⟩
      have hU : (d.piece m.1).U ⊆ planeRegion := by
        obtain ⟨z, -, e'⟩ := hp.1
        rw [e']; exact (connectedComponentIn_subset _ _).trans sdiff_subset
      have h6 : fieldAt (forget r) (f m).1 = p.1 := by simp [fieldAt, forget, RawChain.map, hr']
      have h7 : p.1 = chg γ hWin (localCoord fc) q.1 := h1
      rw [hg, h6, h7]
      exact (bead_of_chart q.1 (hp.2 .left).1 hU ha heq).symm
    have main : plainBeads γ d.out = plainBeads γ (forget r) := by
      refine Quot.sound ⟨⟨f, g, gf, fg⟩, fun m => ?_, fun m m' => ?_⟩
      · rw [hget, hget]
        exact hobj m
      · rw [hget, hget, hget, hget]
        change lab d.out m.1 < lab d.out m'.1 ↔ lab (forget r) (f m).1 < lab (forget r) (f m').1
        have hm : (d.out m.1).isSome := hsd _ ▸ m.2
        have hm' : (d.out m'.1).isSome := hsd _ ▸ m'.2
        rw [hlabr, hlabr, hd.2.2.2 _ _ hm hm', (hdp _ hm).1, (hdp _ hm').1]
        have hlab : lab (RawChain.single q) 0 < lab (RawChain.single q) 0 ↔ False :=
          iff_false_intro (lt_irrefl _)
        rw [hlab, false_or, and_iff_right rfl]
        by_cases hU : (d.piece m.1).U = (d.piece m'.1).U
        · have : m.1 = m'.1 := hd.2.1 _ _ hm hm' ((hdp _ hm).1.trans (hdp _ hm').1.symm) hU
          rw [this]
          exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · exact hO e _ _ (hw ▸ (hdp _ hm).2.1) (hw ▸ (hdp _ hm').2.1) (hdcomp _ hm) (hdcomp _ hm') hU
    exact main.symm
  unfold halfChain MoT.cut
  rw [dite_eq_left H]
  exact key _ H.choose_spec

variable {Ω : Type} [MeasurableSpace Ω]

/-- 19.N19.1: the components of the two halves at time `0` are the pieces. -/
theorem pieces_coupled (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) : MoT.Pf.S19_N1.PieceCharts γ P h ξ := by
  have hclock := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  have hgood : MoT.Pf.S19_N1.RootGood γ P h ξ := by
    filter_upwards [MoT.Pf.S18_N7.goodWalks γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0] with x hx
    have : NeZero (volume : Measure (Fin 0 → ℝ)) := by
      rw [volume_pi, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) (fun a => a.elim0)]
      exact ⟨Measure.dirac_ne_zero⟩
    obtain ⟨s, hs⟩ := hx.exists
    exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), hs⟩
  refine MoT.Pf.S19_N1.pieceCharts_of γ hγ P h ξ hC hgood ?_ ?_
  · filter_upwards [hclock] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  · filter_upwards [hclock] with x hx
    obtain ⟨-, -, -, -, -, τ, -, hτ0, hξ⟩ := hx
    exact ⟨τ, hτ0, hξ⟩

/-- 19.N19.1: each half has a list of its pieces. -/
theorem halfCuts (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ e : Side, ∃ d, IsHalfCut γ (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) e d := by
  filter_upwards [pieces_coupled γ hγ P h ξ hC] with x ha e
  have hW : IsOpen (onSphere (win (halfImage (quantumCurve γ (h x) (ξ x)) 0 e))) :=
    OnePoint.isOpenMap_coe _ (win (halfImage (quantumCurve γ (h x) (ξ x)) 0 e)).2
  obtain ⟨V, occ, h1, h2⟩ := exists_listing hW (image_subset_range _ _)
  exact halfCut_of_listing ha e V occ h1 h2

/-- **The fields of the blocks of the two halves at time `0` are the chains of the root walls**, given the order of the
blocks (19.N19.3) and the chart of a block (19.N19.8). -/
theorem halfFields_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ)
    (hO : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p p' : Piece),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p' →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → IsComp (onSphere (win (halfImage η 0 e))) p'.U →
        p.U ≠ p'.U →
        (p.a .left < p'.a .left ↔ (outward η 0 e).firstIn p.U < (outward η 0 e).firstIn p'.U))
    (hM : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsComp (onSphere (win (halfImage η 0 e))) p.U →
        ((∃ x y, ChordChart f p.U x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧
          b.map f = (outward η 0 e).inBlock p.U) →
        ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (r : RawChain (Dec hWin 1)), IsHalf γ (h x) η 0 e r →
        plainBeads γ (forget r) = halfChain γ e (rootWalls γ (h x) η) := by
  filter_upwards [pieces_coupled γ hγ P h ξ hC, hO, hM] with x ha ho hm
  intro η e r hr
  exact halfFields_det ha ho hm e r hr

end MoT.Pf.S19_N19_3
