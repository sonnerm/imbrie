import imbrie.QULcWord
import imbrie.I1ZRoster
import imbrie.I1ZSkel
import imbrie.I1YRoster
import imbrie.I1YSkel
import imbrie.LR2AuxA

/-! # QULcFam · word families behind the start's ordinary and pending families

Round of 2026-12-07 19:00, worker QULc. Log: `QU_LC_log.md`.

The start `FC.fstartY` reads the actual term behind a roster name through `I1ZSkel`'s family
isomorphisms (`FIso`: `FC.ordIsoYm` for the ordinary family, `OL.get` of `I1YSkel.prunOLY` for the
pending families). This file lifts every such isomorphism to a family of WORDS:

* `WFam` (word families: `ofList`, `add`, `series`, `rotate`, `integral`; `wTailFam`, `wOrdFam`), the
  word origins `wPrun`;
* **`WLift I W`** for an `FIso I : FIso F G`: an equivalence `φ : F.idx ≃ W.idx` with
  `F.term a = val (W.term (φ a))` (the actual sector) and `G.term (I.e a) = (W.term (φ a)).rt` (the
  roster term); constructors for every `FIso` constructor;
* **`tailLift`** (the tail of `Prefix.run` along `tailIso`) and **`olwRun`** (every origin of
  `prunOLY` with its family), by induction on the stage;
* the fiber equivalences between two masks agreeing on the `v`-leaves, at the word level
  (`feq_wOrdFam`, `keys_wPrun`, `feq_wfamAt`), as `LR.LR2.feq_ordFamR`, `keys_yPrun`, `feq_famAt`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULcFam

open ImbrieModel PX.SB I1ZRoster I1ZSkel I1YRoster I1YSkel QULcWord PX.LR.LR2
open Birth.Stage (Numerics Cutoff)

variable {L : ℕ}

/-! ## 1. Word families and word origins -/

/-- A family of words. -/
structure WFam (L : ℕ) where
  idx : Type
  term : idx → Wd L

namespace WFam

def empty (L : ℕ) : WFam L := ⟨Empty, fun e => e.elim⟩

def ofList (xs : List (Wd L)) : WFam L := ⟨Fin xs.length, xs.get⟩

def add (F G : WFam L) : WFam L := ⟨F.idx ⊕ G.idx, Sum.elim F.term G.term⟩

def series (w : ℕ → List (Wd L)) : WFam L :=
  ⟨Σ k : ℕ, Fin (w k).length, fun x => (w x.1).get x.2⟩

/-- `SB.SFam.rotate` on words. -/
def rotate (gs : List (Wd L)) (F : WFam L) : WFam L :=
  ⟨Σ i : F.idx, Σ m : ℕ, Fin (wLayer gs [F.term i] m).length,
    fun x => .sc ((x.2.1.factorial : ℚ)⁻¹) ((wLayer gs [F.term x.1] x.2.1).get x.2.2)⟩

/-- `SB.SFam.integral` on words. -/
def integral (gs : List (Wd L)) (x : Wd L) : WFam L :=
  ⟨Σ m : ℕ, Fin (wLayer gs [x] m).length,
    fun y => .sc (((y.1 + 1).factorial : ℚ)⁻¹) ((wLayer gs [x] y.1).get y.2)⟩

end WFam

/-- `SB.tailFam` on words. -/
def wTailFam : WTail L → WFam L
  | .zero => WFam.empty L
  | .series w => WFam.series w
  | .rotate gs t => (wTailFam t).rotate gs
  | .add t u => (wTailFam t).add (wTailFam u)

/-- The ordinary family of a word state (`SB.ordFam`, `I1ZDefs.ordFamR`). -/
def wOrdFam (s : WSt L) : WFam L := (WFam.ofList s.regular).add (wTailFam s.tail)

/-- A word origin: creation stage, origin word, family. -/
structure WOrig (L : ℕ) where
  born : ℕ
  seed : Wd L
  fam : WFam L

/-- `SB.pinit` on words: the soft letters. -/
def wPinit (μ : ℤ → Bool) (o : ℤ) (L : ℕ) : List (WOrig L) :=
  ((wLeaves L).filter fun x => !μ (o + x.rt.visit.lo)).map fun x => ⟨0, x, WFam.ofList [x]⟩

/-- `SB.pstep` on words: old origins rotated; a new origin with the residual of every selected off
part and its integral transport. -/
def wPstep (j : ℕ) (s : WSt L) (ps : List (WOrig L)) : List (WOrig L) :=
  ps.map (fun p => { p with fam := p.fam.rotate (wGens j s) }) ++
    ((s.regular.filter (wSel j)).map wOff).map fun x =>
      ⟨j, .res x, WFam.integral (wGens j s) (.res x)⟩

/-- **The word origins**, beside `SB.prun` and `I1YRoster.yPrun`. -/
def wPrun (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) : ℕ → List (WOrig L)
  | 0 => wPinit μ o L
  | k + 1 => wPstep (k + 1) (wRun N μ o L k) (wPrun N μ o L k)

/-! ## 2. Lifts of family isomorphisms -/

theorem getElem_of_map_eq {α β : Type} {l : List α} {l' : List β} {f : β → α} (h : l = l'.map f)
    (i : ℕ) (hi : i < l.length) (hi' : i < l'.length) : l[i] = f l'[i] := by
  subst h
  simp

section Lift
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- **A word lift of a family isomorphism** `I : FIso F G`: every actual sector of `F` is the sector
of a word of `W`, whose roster term is the roster term `I` assigns. -/
structure WLift (F : SFam L) (G : RFam L) (I : FIso F G) (W : WFam L) where
  φ : F.idx ≃ W.idx
  hF : ∀ a, F.term a = val χ n γ ω o (W.term (φ a))
  hG : ∀ a, G.term (I.e a) = (W.term (φ a)).rt

theorem layer_eq {gs : List (Prefix.Generator L)} (gws : List (Wd L))
    (hgx : gs = gws.map (gv χ n γ ω o)) {x : Prefix.Regular L} {w : Wd L}
    (hx : x = val χ n γ ω o w) (m : ℕ) :
    Prefix.layer gs [x] m = (wLayer gws [w] m).map (val χ n γ ω o) := by
  rw [val_layer, hgx, hx]
  rfl

theorem rlayer_eq {gs' : List (RT L)} (gws : List (Wd L)) (hgy : gs' = gws.map Wd.rt) {y : RT L}
    {w : Wd L} (hy : y = w.rt) (m : ℕ) : rLayer gs' [y] m = (wLayer gws [w] m).map Wd.rt := by
  rw [rt_layer, hgy, hy]
  rfl

def WLift.empty : WLift χ n γ ω o (SFam.empty L) (RFam.empty L) FIso.empty (WFam.empty L) where
  φ := Equiv.refl Empty
  hF := fun e => e.elim
  hG := fun e => e.elim

def WLift.ofList {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LSk xs ys) (ws : List (Wd L))
    (hx : xs = ws.map (val χ n γ ω o)) (hy : ys = ws.map Wd.rt) :
    WLift χ n γ ω o (SFam.ofList xs) (RFam.ofList ys) (FIso.ofList h) (WFam.ofList ws) where
  φ := finCongr (by rw [hx, List.length_map])
  hF := fun a => by
    show xs.get a = val χ n γ ω o (ws.get (finCongr _ a))
    simp only [List.get_eq_getElem]
    exact getElem_of_map_eq hx _ _ _
  hG := fun a => by
    show ys.get (finCongr h.length a) = (ws.get (finCongr _ a)).rt
    simp only [List.get_eq_getElem]
    exact getElem_of_map_eq hy _ _ _

def WLift.add {F F' : SFam L} {G G' : RFam L} {I : FIso F G} {J : FIso F' G'} {W W' : WFam L}
    (A : WLift χ n γ ω o F G I W) (B : WLift χ n γ ω o F' G' J W') :
    WLift χ n γ ω o (F.add F') (G.add G') (FIso.add I J) (W.add W') where
  φ := Equiv.sumCongr A.φ B.φ
  hF := fun a => match a with
    | .inl a => A.hF a
    | .inr b => B.hF b
  hG := fun a => match a with
    | .inl a => A.hG a
    | .inr b => B.hG b

def WLift.series {w : ℕ → List (Prefix.Regular L)} {w' : ℕ → List (RT L)}
    (h : ∀ k, LSk (w k) (w' k)) (ww : ℕ → List (Wd L)) (hx : ∀ k, w k = (ww k).map (val χ n γ ω o))
    (hy : ∀ k, w' k = (ww k).map Wd.rt) :
    WLift χ n γ ω o (SFam.series w) (RFam.series w') (FIso.series h) (WFam.series ww) where
  φ := Equiv.sigmaCongrRight fun k => finCongr (by rw [hx k, List.length_map])
  hF := fun a => by
    obtain ⟨k, j⟩ := a
    show (w k).get j = val χ n γ ω o ((ww k).get (finCongr _ j))
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    exact getElem_of_map_eq (hx k) _ _ _
  hG := fun a => by
    obtain ⟨k, j⟩ := a
    show (w' k).get (finCongr (h k).length j) = ((ww k).get (finCongr _ j)).rt
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    exact getElem_of_map_eq (hy k) _ _ _

def WLift.rotate {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    (gws : List (Wd L)) (hgx : gs = gws.map (gv χ n γ ω o)) (hgy : gs' = gws.map Wd.rt)
    {F : SFam L} {G : RFam L} {I : FIso F G} {W : WFam L} (A : WLift χ n γ ω o F G I W) :
    WLift χ n γ ω o (F.rotate gs) (G.rotate gs') (FIso.rotate hg I) (W.rotate gws) where
  φ := Equiv.sigmaCongr A.φ fun a => Equiv.sigmaCongrRight fun m => finCongr (by
    rw [layer_eq χ n γ ω o gws hgx (A.hF a) m, List.length_map])
  hF := fun a => by
    obtain ⟨a0, m, j⟩ := a
    show Prefix.scale ((m.factorial : ℝ)⁻¹) ((Prefix.layer gs [F.term a0] m).get j) =
      Prefix.scale ((((m.factorial : ℚ))⁻¹ : ℚ) : ℝ)
        (val χ n γ ω o ((wLayer gws [W.term (A.φ a0)] m).get (finCongr _ j)))
    rw [← cast_inv_fact]
    congr 1
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    exact getElem_of_map_eq (layer_eq χ n γ ω o gws hgx (A.hF a0) m) _ _ _
  hG := fun a => by
    obtain ⟨a0, m, j⟩ := a
    show rScale ((m.factorial : ℚ)⁻¹) ((rLayer gs' [G.term (I.e a0)] m).get (finCongr _ j)) =
      rScale ((m.factorial : ℚ)⁻¹) ((wLayer gws [W.term (A.φ a0)] m).get (finCongr _ j)).rt
    congr 1
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    exact getElem_of_map_eq (rlayer_eq gws hgy (A.hG a0) m) _ _ _

def WLift.integral {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    (gws : List (Wd L)) (hgx : gs = gws.map (gv χ n γ ω o)) (hgy : gs' = gws.map Wd.rt)
    {x : Prefix.Regular L} {x' : RT L} (hx : skOf x = x'.sk) (w : Wd L)
    (hxw : x = val χ n γ ω o w) (hxw' : x' = w.rt) :
    WLift χ n γ ω o (SFam.integral gs x) (RFam.integral gs' x') (FIso.integral hg hx)
      (WFam.integral gws w) where
  φ := Equiv.sigmaCongrRight fun m => finCongr (by
    rw [layer_eq χ n γ ω o gws hgx hxw m, List.length_map])
  hF := fun a => by
    obtain ⟨m, j⟩ := a
    show Prefix.scale (((m + 1).factorial : ℝ)⁻¹) ((Prefix.layer gs [x] m).get j) =
      Prefix.scale (((((m + 1).factorial : ℚ))⁻¹ : ℚ) : ℝ)
        (val χ n γ ω o ((wLayer gws [w] m).get (finCongr _ j)))
    rw [← cast_inv_fact]
    congr 1
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    exact getElem_of_map_eq (layer_eq χ n γ ω o gws hgx hxw m) _ _ _
  hG := fun a => by
    obtain ⟨m, j⟩ := a
    show rScale (((m + 1).factorial : ℚ)⁻¹) ((rLayer gs' [x'] m).get (finCongr _ j)) =
      rScale (((m + 1).factorial : ℚ)⁻¹) ((wLayer gws [w] m).get (finCongr _ j)).rt
    congr 1
    simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    exact getElem_of_map_eq (rlayer_eq gws hgy hxw' m) _ _ _

end Lift

/-! ## 3. The tail of the prefix run -/

/-- The words of the series node of stage `j`, read on the roster. -/
theorem wcor_rt (j : ℕ) (s : WSt L) (k : ℕ) :
    rCorrection (yGens j s.rt) ((s.rt.regular.filter (rSelect j)).map yOff)
      ((s.rt.diagonal ++ (s.rt.regular.filter (rSelect j)).map yDiag) ++
        s.rt.regular.filter (fun x => !rSelect j x)) k =
    (wCorrection (wGens j s) ((s.regular.filter (wSel j)).map wOff)
      ((s.diagonal ++ (s.regular.filter (wSel j)).map wDiag) ++
        s.regular.filter (fun x => !wSel j x)) k).map Wd.rt := by
  have hc : (s.regular.filter (wSel j)).map Wd.rt = s.rt.regular.filter (rSelect j) :=
    filter_rt _ _
  have hn : (s.regular.filter (fun x => !wSel j x)).map Wd.rt =
      s.rt.regular.filter (fun x => !rSelect j x) := filter_rt (fun x => !rSelect j x) _
  have hd : ((s.regular.filter (wSel j)).map wDiag).map Wd.rt =
      (s.rt.regular.filter (rSelect j)).map yDiag := by
    rw [← hc, List.map_map, List.map_map]
    rfl
  have ho : ((s.regular.filter (wSel j)).map wOff).map Wd.rt =
      (s.rt.regular.filter (rSelect j)).map yOff := by
    rw [← hc, List.map_map, List.map_map]
    rfl
  rw [rt_correction, rt_wGens, ho, List.map_append, List.map_append, hd, hn]
  rfl

section Tail
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- **The tail of `Prefix.run` along `tailIso`, lifted to the word run.** -/
def tailLift (N : ℕ) (μ : ℤ → Bool) : (k : ℕ) →
    (h : TailRel (Prefix.run χ n N μ γ ω o L k).tail (yRun N μ o L k).tail) →
    WLift χ n γ ω o (tailFam (Prefix.run χ n N μ γ ω o L k).tail) (rTailFam (yRun N μ o L k).tail)
      (tailIso _ _ h) (wTailFam (wRun N μ o L k).tail)
  | 0, _ => WLift.empty χ n γ ω o
  | k + 1, h =>
    have hv := (val_wRun χ n γ ω o N μ (k + 1)).tail
    WLift.add χ n γ ω o
      (WLift.rotate χ n γ ω o h.1.1 (wGens (k + 1) (wRun N μ o L k)) hv.1.1
        (by rw [rt_wGens, rt_wRun]) (tailLift N μ k h.1.2))
      (WLift.series χ n γ ω o h.2 _ hv.2
        (fun k' => by rw [← rt_wRun N μ o k]; exact wcor_rt (k + 1) (wRun N μ o L k) (k' + N)))

end Tail

/-! ## 4. The origins of the prefix -/

section Orig
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- The facts on an origin: creation stages and origin words. -/
def OFact (p : POrig L) (r : ROrig L) (w : WOrig L) : Prop :=
  p.born = w.born ∧ r.born = w.born ∧ p.seed = val χ n γ ω o w.seed ∧ r.seed = w.seed.rt

/-- **A word lift of a list of origins**: the facts and a `WLift` of every family isomorphism. -/
def OLW : {ps : List (POrig L)} → {rs : List (ROrig L)} → OL ps rs → List (WOrig L) → Type
  | _, _, .nil, [] => Unit
  | _, _, .nil, _ :: _ => Empty
  | _, _, .cons _ _ _ _, [] => Empty
  | _, _, @OL.cons _ p r _ _ _ _ I tl, w :: ws =>
    WLift χ n γ ω o p.fam r.fam I w.fam × PLift (OFact χ n γ ω o p r w) × OLW tl ws

/-- **The lift of the `i`-th origin.** -/
def OLW.get : {ps : List (POrig L)} → {rs : List (ROrig L)} → (h : OL ps rs) →
    (ws : List (WOrig L)) → OLW χ n γ ω o h ws → (i : Fin ps.length) →
    Σ' (hi : i.val < ws.length),
      WLift χ n γ ω o (ps.get i).fam (rs.get (Fin.cast h.length i)).fam (h.get i) (ws.get ⟨i.val, hi⟩).fam ×
        PLift (OFact χ n γ ω o (ps.get i) (rs.get (Fin.cast h.length i)) (ws.get ⟨i.val, hi⟩))
  | _, _, .nil, _, _, i => i.elim0
  | _, _, .cons _ _ _ _, [], x, _ => x.elim
  | _, _, .cons _ _ _ _, _ :: _, x, ⟨0, _⟩ => ⟨by simp, x.1, x.2.1⟩
  | _, _, .cons _ _ _ tl, _ :: ws, x, ⟨i + 1, hi⟩ =>
    have r := OLW.get tl ws x.2.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    ⟨by simpa using r.1, r.2⟩

def OLW.append : {ps ps' : List (POrig L)} → {rs rs' : List (ROrig L)} → (I : OL ps rs) →
    (J : OL ps' rs') → (ws ws' : List (WOrig L)) → OLW χ n γ ω o I ws → OLW χ n γ ω o J ws' →
    OLW χ n γ ω o (I.append J) (ws ++ ws')
  | _, _, _, _, .nil, _, [], _, _, y => y
  | _, _, _, _, .nil, _, _ :: _, _, x, _ => x.elim
  | _, _, _, _, .cons _ _ _ _, _, [], _, x, _ => x.elim
  | _, _, _, _, .cons _ _ _ tl, J, _ :: ws, ws', x, y =>
    (x.1, x.2.1, OLW.append tl J ws ws' x.2.2 y)

def OLW.mapRot {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    (gws : List (Wd L)) (hgx : gs = gws.map (gv χ n γ ω o)) (hgy : gs' = gws.map Wd.rt) :
    {ps : List (POrig L)} → {rs : List (ROrig L)} → (I : OL ps rs) → (ws : List (WOrig L)) →
    OLW χ n γ ω o I ws →
      OLW χ n γ ω o (OL.mapRot hg I) (ws.map fun p => { p with fam := p.fam.rotate gws })
  | _, _, .nil, [], _ => ()
  | _, _, .nil, _ :: _, x => x.elim
  | _, _, .cons _ _ _ _, [], x => x.elim
  | _, _, .cons _ _ _ tl, _ :: ws, x =>
    (WLift.rotate χ n γ ω o hg gws hgx hgy x.1, x.2.1, OLW.mapRot hg gws hgx hgy tl ws x.2.2)

/-- The new origins of a stage. -/
def OLW.ofMapInt {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    (gws : List (Wd L)) (hgx : gs = gws.map (gv χ n γ ω o)) (hgy : gs' = gws.map Wd.rt) (j : ℕ)
    (hb : ∀ (x : Prefix.Regular L) (y : RT L), skOf x = y.sk →
      (⟨j, Prefix.residual χ n ω o x, SFam.integral gs (Prefix.residual χ n ω o x)⟩ : POrig L).born =
        (⟨j, y, RFam.integral gs' y⟩ : ROrig L).born)
    (hs : ∀ (x : Prefix.Regular L) (y : RT L), skOf x = y.sk →
      skOf (⟨j, Prefix.residual χ n ω o x, SFam.integral gs (Prefix.residual χ n ω o x)⟩ :
        POrig L).seed = (⟨j, y, RFam.integral gs' y⟩ : ROrig L).seed.sk) :
    (xs : List (Prefix.Regular L)) → (ys : List (RT L)) → (h : LSk xs ys) → (wxs : List (Wd L)) →
    xs = wxs.map (val χ n γ ω o) → ys = wxs.map Wd.rt →
    OLW χ n γ ω o
      (OL.ofMap (fun x => ⟨j, Prefix.residual χ n ω o x, SFam.integral gs (Prefix.residual χ n ω o x)⟩)
        (fun y => ⟨j, y, RFam.integral gs' y⟩) hb hs (fun _ _ h => FIso.integral hg h) xs ys h)
      (wxs.map fun x => ⟨j, .res x, WFam.integral gws (.res x)⟩)
  | [], [], _, [], _, _ => ()
  | x :: xs, y :: ys, h, w :: ws, hx, hy =>
    have hx1 : x = val χ n γ ω o w := (List.cons.inj hx).1
    have hy1 : y = w.rt := (List.cons.inj hy).1
    (WLift.integral χ n γ ω o hg gws hgx hgy (x := Prefix.residual χ n ω o x) (x' := y)
        (lsk_cons.mp h).1 (.res w) (by rw [hx1]; rfl) hy1,
      ⟨rfl, rfl, by rw [hx1]; rfl, hy1⟩,
      OLW.ofMapInt hg gws hgx hgy j hb hs xs ys (lsk_cons.mp h).2 ws (List.cons.inj hx).2
        (List.cons.inj hy).2)
  | [], [], _, _ :: _, hx, _ => absurd hx (by simp)
  | _ :: _, _, _, [], hx, _ => absurd hx (by simp)
  | [], _ :: _, h, _, _, _ => absurd h.length (by simp)
  | _ :: _, [], h, _, _, _ => absurd h.length (by simp)

/-- The soft letters. -/
def OLW.ofMapLeaf
    (hb : ∀ (x : Prefix.Regular L) (y : RT L), skOf x = y.sk →
      (⟨0, x, SFam.ofList [x]⟩ : POrig L).born = (⟨0, y, RFam.ofList [y]⟩ : ROrig L).born)
    (hs : ∀ (x : Prefix.Regular L) (y : RT L), skOf x = y.sk →
      skOf (⟨0, x, SFam.ofList [x]⟩ : POrig L).seed = (⟨0, y, RFam.ofList [y]⟩ : ROrig L).seed.sk) :
    (xs : List (Prefix.Regular L)) → (ys : List (RT L)) → (h : LSk xs ys) → (wxs : List (Wd L)) →
    xs = wxs.map (val χ n γ ω o) → ys = wxs.map Wd.rt →
    OLW χ n γ ω o
      (OL.ofMap (fun x => ⟨0, x, SFam.ofList [x]⟩) (fun y => ⟨0, y, RFam.ofList [y]⟩) hb hs
        (fun _ _ h => FIso.ofList (lsk_single h)) xs ys h)
      (wxs.map fun x => ⟨0, x, WFam.ofList [x]⟩)
  | [], [], _, [], _, _ => ()
  | x :: xs, y :: ys, h, w :: ws, hx, hy =>
    have hx1 : x = val χ n γ ω o w := (List.cons.inj hx).1
    have hy1 : y = w.rt := (List.cons.inj hy).1
    (WLift.ofList χ n γ ω o (lsk_single (lsk_cons.mp h).1) [w] (by rw [hx1]; rfl) (by rw [hy1]; rfl),
      ⟨rfl, rfl, hx1, hy1⟩,
      OLW.ofMapLeaf hb hs xs ys (lsk_cons.mp h).2 ws (List.cons.inj hx).2 (List.cons.inj hy).2)
  | [], [], _, _ :: _, hx, _ => absurd hx (by simp)
  | _ :: _, _, _, [], hx, _ => absurd hx (by simp)
  | [], _ :: _, h, _, _, _ => absurd h.length (by simp)
  | _ :: _, [], h, _, _, _ => absurd h.length (by simp)

theorem leaves_rel_soft (μ : ℤ → Bool) :
    (Prefix.leaves γ ω o L).filter (fun x => !μ (o + x.visit.lo)) =
      ((wLeaves L).filter fun w => !μ (o + w.rt.visit.lo)).map (val χ n γ ω o) := by
  rw [← val_wLeaves χ n γ ω o L, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [val_visit]

theorem rleaves_rel_soft (μ : ℤ → Bool) :
    (rLeaves L).filter (fun x => !μ (o + x.visit.lo)) =
      ((wLeaves L).filter fun w => !μ (o + w.rt.visit.lo)).map Wd.rt := by
  rw [← rt_wLeaves L, List.filter_map]
  rfl

/-- **Every origin of `prunOLY` with its family, lifted to the word origins.** -/
def olwRun (N : ℕ) (μ : ℤ → Bool) :
    (k : ℕ) → OLW χ n γ ω o (prunOLY χ n N μ γ ω o L k) (wPrun N μ o L k)
  | 0 =>
    OLW.ofMapLeaf χ n γ ω o _ _ _ _ _ ((wLeaves L).filter fun x => !μ (o + x.rt.visit.lo))
      (leaves_rel_soft χ n γ ω o μ) (rleaves_rel_soft o μ)
  | k + 1 =>
    have hR := val_wRun χ n γ ω o N μ k
    have hgx : Prefix.generators χ n ω o (k + 1) (Prefix.run χ n N μ γ ω o L k) =
        (wGens (k + 1) (wRun N μ o L k)).map (gv χ n γ ω o) := val_gens χ n γ ω o (k + 1) hR.reg
    have hgy : yGens (k + 1) (yRun N μ o L k) = (wGens (k + 1) (wRun N μ o L k)).map Wd.rt := by
      rw [rt_wGens, rt_wRun]
    OLW.append χ n γ ω o _ _ _ _ (OLW.mapRot χ n γ ω o _ _ hgx hgy _ _ (olwRun N μ k))
      (OLW.ofMapInt χ n γ ω o _ _ hgx hgy (k + 1) _ _ _ _ _
        (((wRun N μ o L k).regular.filter (wSel (k + 1))).map wOff)
        (by
          rw [hR.reg, val_filter_sel, List.map_map, List.map_map]
          apply List.map_congr_left
          intro x _
          exact (val_wOff χ n γ ω o x).symm)
        (by
          rw [← rt_wRun N μ o k]
          show ((((wRun N μ o L k).regular.map Wd.rt).filter (rSelect (k + 1))).map yOff) = _
          rw [← filter_rt, List.map_map, List.map_map]
          rfl))

end Orig

/-! ## 5. Fiber equivalences between two masks, at the word level -/

/-- A filter of a mapped list. -/
theorem wfilter_map_of {v : Wd L → Bool} {γ : Type} (g : γ → Wd L) (w : γ → Bool)
    (hg : ∀ x, v (g x) = w x) (xs : List γ) : (xs.map g).filter v = (xs.filter w).map g := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hg x

/-- **Reindexing a fiber equivalence along an equivalence of index types.** -/
theorem feq_reindex {β α α₂ α' : Type} {V : β → Prop} {τ : α → β} {τ₂ : α₂ → β} {τ' : α' → β}
    (e : α₂ ≃ α) (he : ∀ a, τ (e a) = τ₂ a) (h : FEq V τ τ') : FEq V τ₂ τ' := fun t ht =>
  ⟨(e.subtypeEquiv fun a => by rw [he]).trans (Classical.choice (h t ht))⟩

section Fam
variable {v : Wd L → Bool} (hv : HullW v)

theorem feq_wsigmaList (w w' : ℕ → List (Wd L)) (f : ℕ → Wd L → Wd L) (hf : ∀ m x, v (f m x) = v x)
    (h : ∀ m, (w m).filter v = (w' m).filter v) :
    FEq (fun t => v t = true) (fun x : Σ m, Fin (w m).length => f x.1 ((w x.1).get x.2))
      (fun x : Σ m, Fin (w' m).length => f x.1 ((w' x.1).get x.2)) :=
  FEq.sigma (B := fun m => Fin (w m).length) (B' := fun m => Fin (w' m).length)
    (g := fun m j => f m ((w m).get j)) (g' := fun m j => f m ((w' m).get j)) fun m =>
    feq_list (f m) (f m) (w m) (w' m) (by
      rw [wfilter_map_of (f m) v (hf m), wfilter_map_of (f m) v (hf m), h m])

include hv

theorem wlayer_filter_eq {gs gs' : List (Wd L)} (hg : gs.filter v = gs'.filter v) (xs : List (Wd L))
    (m : ℕ) : (wLayer gs xs m).filter v = (wLayer gs' xs m).filter v := by
  rw [wfilter_layer hv, wfilter_layer hv, hg]

theorem wdown_layer {gs : List (Wd L)} {y z : Wd L} {m : ℕ} (hz : z ∈ wLayer gs [y] m)
    (h : v z = true) : v y = true := by
  have hz' : z ∈ (wLayer gs [y] m).filter v := List.mem_filter.mpr ⟨hz, h⟩
  rw [wfilter_layer hv] at hz'
  cases hy : v y
  · have hnil : ∀ p, wLayer (gs.filter v) [] p = [] := by
      intro p
      induction p with
      | zero => rfl
      | succ p ih =>
        show ((gs.filter v).flatMap fun g => wChildren g (wLayer (gs.filter v) [] p)) = []
        rw [ih]
        simp [wChildren]
    simp [hy, hnil] at hz'
  · rfl

theorem feq_wrotate {F G : WFam L} (h : FEq (fun t => v t = true) F.term G.term)
    {gs gs' : List (Wd L)} (hg : gs.filter v = gs'.filter v) :
    FEq (fun t => v t = true) (F.rotate gs).term (G.rotate gs').term :=
  FEq.bind (B := fun y => Σ m, Fin (wLayer gs [y] m).length)
    (B' := fun y => Σ m, Fin (wLayer gs' [y] m).length)
    (g := fun y z => .sc ((z.1.factorial : ℚ)⁻¹) ((wLayer gs [y] z.1).get z.2))
    (g' := fun y z => .sc ((z.1.factorial : ℚ)⁻¹) ((wLayer gs' [y] z.1).get z.2)) h
    (fun y => feq_wsigmaList (fun m => wLayer gs [y] m) (fun m => wLayer gs' [y] m)
      (fun m => Wd.sc ((m.factorial : ℚ)⁻¹)) (fun _ x => hv.sc _ x)
      fun m => wlayer_filter_eq hv hg [y] m)
    (fun y z hz => wdown_layer hv (List.get_mem _ _) (by rw [← hv.sc _ _]; exact hz))
    (fun y z hz => wdown_layer hv (List.get_mem _ _) (by rw [← hv.sc _ _]; exact hz))

theorem feq_wintegral {gs gs' : List (Wd L)} (hg : gs.filter v = gs'.filter v) (x : Wd L) :
    FEq (fun t => v t = true) (WFam.integral gs x).term (WFam.integral gs' x).term :=
  feq_wsigmaList (fun m => wLayer gs [x] m) (fun m => wLayer gs' [x] m)
    (fun m => Wd.sc ((((m + 1).factorial : ℕ) : ℚ)⁻¹)) (fun _ x => hv.sc _ x)
    fun m => wlayer_filter_eq hv hg [x] m

theorem feq_wtRes (t : WTail L) :
    FEq (fun t => v t = true) (wTailFam t).term (wTailFam (wtRes v t)).term := by
  induction t with
  | zero => exact FEq.rfl'
  | series w =>
    exact feq_wsigmaList w (fun k => (w k).filter v) (fun _ x => x) (fun _ _ => rfl)
      fun m => (wfilter_idem v (w m)).symm
  | rotate gs t ih => exact feq_wrotate hv ih (wfilter_idem v gs).symm
  | add t u iht ihu => exact FEq.sum iht ihu

/-- **The ordinary word families of two word states with the same `v`-part are `v`-equivalent.** -/
theorem feq_wOrdFam {s s' : WSt L} (h : wRes v s = wRes v s') :
    FEq (fun t => v t = true) (wOrdFam s).term (wOrdFam s').term := by
  have ht : wtRes v s.tail = wtRes v s'.tail := congrArg WSt.tail h
  have hr : s.regular.filter v = s'.regular.filter v := congrArg WSt.regular h
  refine FEq.sum (feq_list (fun x => x) (fun x => x) s.regular s'.regular (by simpa using hr)) ?_
  have h2 := (feq_wtRes hv s'.tail).symm
  rw [← ht] at h2
  exact (feq_wtRes hv s.tail).trans h2

end Fam

/-- **The family of a word origin** created at stage `b` with origin word `x`, at stage `k`. -/
def wfamAt (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) (b : ℕ) (x : Wd L) : ℕ → WFam L
  | 0 => WFam.ofList [x]
  | k + 1 => if b = k + 1 then WFam.integral (wGens (k + 1) (wRun N μ o L k)) x
      else (wfamAt N μ o L b x k).rotate (wGens (k + 1) (wRun N μ o L k))

theorem wPrun_fam (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ p ∈ wPrun N μ o L k, p.born ≤ k ∧ p.fam = wfamAt N μ o L p.born p.seed k := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨le_rfl, rfl⟩
  | succ k ih =>
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp h
      obtain ⟨hb, hf⟩ := ih p0 hp0
      refine ⟨show p0.born ≤ k + 1 by omega, ?_⟩
      show p0.fam.rotate _ = wfamAt N μ o L p0.born p0.seed (k + 1)
      have hne : ¬ p0.born = k + 1 := by omega
      simp only [wfamAt, hne, ↓reduceIte, hf]
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      refine ⟨le_rfl, ?_⟩
      show WFam.integral _ (.res x) = wfamAt N μ o L (k + 1) (.res x) (k + 1)
      simp only [wfamAt, ↓reduceIte]

/-- The key of a word origin: creation stage and origin word. -/
def wokey (p : WOrig L) : ℕ × Wd L := (p.born, p.seed)

section Orig2
variable {v : Wd L → Bool} (hv : HullW v) (N : ℕ) {μ μ' : ℤ → Bool} {o : ℤ}
  (hm : ∀ x ∈ wLeaves L, v x = true → μ (o + x.rt.visit.lo) = μ' (o + x.rt.visit.lo))
include hv hm

theorem wgens_filter (j k : ℕ) :
    (wGens j (wRun N μ o L k)).filter v = (wGens j (wRun N μ' o L k)).filter v := by
  rw [← wGens_wRes hv, ← wGens_wRes hv, wRes_wRun hv N hm k]

theorem feq_wfamAt (b : ℕ) (x : Wd L) (k : ℕ) :
    FEq (fun t => v t = true) (wfamAt N μ o L b x k).term (wfamAt N μ' o L b x k).term := by
  induction k with
  | zero => exact FEq.rfl'
  | succ k ih =>
    by_cases hb : b = k + 1
    · have e : ∀ ν : ℤ → Bool, wfamAt N ν o L b x (k + 1) =
          WFam.integral (wGens (k + 1) (wRun N ν o L k)) x := fun ν => by simp [wfamAt, hb]
      rw [e, e]
      exact feq_wintegral hv (wgens_filter hv N hm (k + 1) k) x
    · have e : ∀ ν : ℤ → Bool, wfamAt N ν o L b x (k + 1) =
          (wfamAt N ν o L b x k).rotate (wGens (k + 1) (wRun N ν o L k)) := fun ν => by
        simp [wfamAt, hb]
      rw [e, e]
      exact feq_wrotate hv ih (wgens_filter hv N hm (k + 1) k)

omit hv hm in
theorem wkeys_pinit (μ : ℤ → Bool) (o : ℤ) :
    (wPinit μ o L).map wokey =
      ((wLeaves L).filter fun x => !μ (o + x.rt.visit.lo)).map fun x => (0, x) := by
  simp [wPinit, wokey, Function.comp_def]

omit hv hm in
theorem wkeys_pstep (j : ℕ) (s : WSt L) (ps : List (WOrig L)) :
    (wPstep j s ps).map wokey =
      ps.map wokey ++ ((s.regular.filter (wSel j)).map wOff).map fun x => (j, Wd.res x) := by
  simp [wPstep, wokey, Function.comp_def]

omit hm in
theorem wfilter_pair (j : ℕ) (l : List (Wd L)) :
    (l.map fun x => (j, Wd.res x)).filter (fun q : ℕ × Wd L => v q.2) =
      (l.filter v).map fun x => (j, Wd.res x) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hv.res x

omit hv hm in
theorem wfilter_pair0 (l : List (Wd L)) :
    (l.map fun x => ((0 : ℕ), x)).filter (fun q : ℕ × Wd L => v q.2) =
      (l.filter v).map fun x => ((0 : ℕ), x) := by
  rw [List.filter_map]
  rfl

/-- **The word origins of the two masks with origin word in `v` agree**, with their stages. -/
theorem keys_wPrun (k : ℕ) :
    ((wPrun N μ o L k).map wokey).filter (fun q => v q.2) =
      ((wPrun N μ' o L k).map wokey).filter (fun q => v q.2) := by
  induction k with
  | zero =>
    simp only [wPrun]
    rw [wkeys_pinit, wkeys_pinit, wfilter_pair0, wfilter_pair0, wfilter_comm, wfilter_comm _ v]
    congr 1
    apply List.filter_congr
    intro x hx
    rw [List.mem_filter] at hx
    rw [hm x hx.1 hx.2]
  | succ k ih =>
    have hr : (wRun N μ o L k).regular.filter v = (wRun N μ' o L k).regular.filter v :=
      congrArg WSt.regular (wRes_wRun hv N hm k)
    simp only [wPrun]
    rw [wkeys_pstep, wkeys_pstep, List.filter_append, List.filter_append, ih,
      wfilter_pair hv, wfilter_pair hv, wfilter_off hv, wfilter_off hv, wfilter_comm,
      wfilter_comm _ v, hr]

end Orig2

end QULcFam
