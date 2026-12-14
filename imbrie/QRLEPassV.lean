import imbrie.QRLEPassN
import imbrie.QRLEPassW
import imbrie.QRLE
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPShell
import imbrie.I1RPAcc
import imbrie.I1RPSeeds
import imbrie.I1RPWords
import imbrie.I1RPPend
import imbrie.I1JPass
import imbrie.I1JRZ
import imbrie.I1QWord
import imbrie.QULocNF

/-! # QRLEPassV · values of the correspondence at arbitrary primitives agreeing in the sense of `PrimAgree` -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRLE.PassV

open MBL ImbrieModel PX PX.PW I1RLDefs I1QNat I1RPShell I1RPAcc I1RPSeeds
  I1RPWords I1RPPend I1JPass I1JRZ I1QWord QULocNF

variable {L : ℕ} {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

theorem nestN_corr (P : Params) (X : State L) (lng : X.ord.idx → Prop) (π : I1WPass.Prim X)
    (P' : Params) (X' : State L) (lng' : X'.ord.idx → Prop) (π' : I1WPass.Prim X')
    {F F' : Op L} (hF : F' = F) {m : ℕ} (ws : Fin m → AccN P X lng) (ws' : Fin m → AccN P' X' lng')
    (h : ∀ k, I1WPass.Ahat P' X' π' (ws' k).1.1 (ws' k).1.2 = I1WPass.Ahat P X π (ws k).1.1 (ws k).1.2) :
    nestN P' X' lng' π' F' ws' = nestN P X lng π F ws := by
  subst hF
  unfold nestN
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.foldl_map, List.foldl_map]
  apply List.foldl_ext
  intro Z k _
  rw [h k]

section Acc
variable (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
  (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
  (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : QUZ.C.ValInZ P P' K e Zn Zn')
  (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (hπ : QRLE.PrimAgree e K π π')
include hπ h

theorem ahat_acc (x : {x : AccIx P Y.st lng // Y.st.part.phys (tbX P Y.st lng x) ⊆ K}) :
    I1WPass.Ahat P' Y'.st π' (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.1
        (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.2 =
      I1WPass.Ahat P Y.st π x.1.1.1 x.1.1.2 := by
  obtain ⟨g, hg, t, h1, h2, h3, h4⟩ := eAccK_val e hm hf hf' hL hb hb' hcl hcl' hKK x
  rw [h1, h2, h3, h4]
  exact PassW.ahat_shell e hm h.sv hb hb' hcl hcl' g hg π π' (hπ g hg).2.1 t


omit hπ h in
theorem ocoefN_kind {X X' : State L} {Q Q' : Params} {l : X.ord.idx → Prop} {l' : X'.ord.idx → Prop}
    (s : OSeedN Q X l) (s' : OSeedN Q' X' l') (hk : s'.1.2 = s.1.2) (m : ℕ) :
    ocoefN Q' X' l' s' m = ocoefN Q X l s m := by
  obtain ⟨⟨a, b⟩, _⟩ := s
  obtain ⟨⟨a', b'⟩, _⟩ := s'
  simp only at hk
  subst hk
  rfl

omit hπ h in
/-- The value of an ordinary seed reads only its pair. -/
def osF (X : State L) (π : I1WPass.Prim X) (i : X.ord.idx) : Weak.SeedKind → Op L
  | .unsel => (X.ord.entry i).op
  | .diag => π.gd i
  | .off => I1WPass.goff X π i
  | .res => 0
  | .long => 0

/-- The seeds of the correspondence carry equal values. -/
theorem osop_eq (s : {s : OSeed P Y.st lng // pOS P K Y lng s}) :
    osOpN P' Y'.st lng' π' (oseedE P' Y' lng' (I1WPass.rulePrim P' Y'.st) (eOSK e hm hf hf' hL hKK s).1) =
      osOpN P Y.st lng π (oseedE P Y lng (I1WPass.rulePrim P Y.st) s.1) := by
  have hg := oSupp_of_pOS hKK s
  have h0 := eOSK_fst e hm hf hf' hL hKK s hg
  have hb0 : Y.st.part.phys (Y.st.ord.entry s.1.1.1.1).book ⊆ K := by
    rw [← sBook_ord P Y.st lng s.1.1 s.1.2]; exact s.2.2
  show osF Y'.st π' ((eOSK e hm hf hf' hL hKK s).1.1.1).1 ((eOSK e hm hf hf' hL hKK s).1.1.1).2 =
    osF Y.st π s.1.1.1.1 s.1.1.1.2
  rw [h0]
  show osF Y'.st π' (e.eo ⟨s.1.1.1.1, hg⟩).1 s.1.1.1.2 = osF Y.st π s.1.1.1.1 s.1.1.1.2
  have hg1 := (hπ ⟨s.1.1.1.1, hg⟩ hb0).1
  have hv := h.val.ord ⟨s.1.1.1.1, hg⟩
  cases hκ : s.1.1.1.2 <;> simp only [osF]
  · exact hv
  · exact hg1
  · unfold I1WPass.goff
    rw [hg1]
    exact congrArg₂ _ hv rfl

omit hπ h in
/-- The value of an ordinary word as a function of its generic form. -/
def wordOp (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (π : I1WPass.Prim Y.st)
    (u : WordT (OSeed P Y.st lng) (AccIx P Y.st lng) (fun s => sBook P Y.st lng s.1) (tbX P Y.st lng)) :
    Op L :=
  ((ocoefN P Y.st lng (oseedE P Y lng (I1WPass.rulePrim P Y.st) u.2.1.1) u.1 : ℝ) : ℂ) •
    nestN P Y.st lng π (osOpN P Y.st lng π (oseedE P Y lng (I1WPass.rulePrim P Y.st) u.2.1.1))
      (fun k => accE P Y lng (I1WPass.rulePrim P Y.st) (u.2.1.2 k))

theorem wordOp_corr (u : {v : WordT (OSeed P Y.st lng) (AccIx P Y.st lng) (fun s => sBook P Y.st lng s.1)
      (tbX P Y.st lng) // pOS P K Y lng v.2.1.1 ∧ ∀ i, pA P K Y lng (v.2.1.2 i)}) :
    wordOp P' Y' lng' π' (eOWv e hm hf hf' hL hb hb' hcl hcl' hKK u).1 = wordOp P Y lng π u.1 := by
  have hk := congrArg Prod.snd (eOSK_fst e hm hf hf' hL hKK ⟨u.1.2.1.1, u.2.1⟩ (oSupp_of_pOS hKK ⟨u.1.2.1.1, u.2.1⟩))
  unfold wordOp
  have e1 := osop_eq e hm hf hf' hL hKK h π π' hπ ⟨u.1.2.1.1, u.2.1⟩
  have e2 := ocoefN_kind (oseedE P Y lng (I1WPass.rulePrim P Y.st) u.1.2.1.1)
    (oseedE P' Y' lng' (I1WPass.rulePrim P' Y'.st) (eOSK e hm hf hf' hL hKK ⟨u.1.2.1.1, u.2.1⟩).1) hk u.1.1
  show ((ocoefN P' Y'.st lng' (oseedE P' Y' lng' (I1WPass.rulePrim P' Y'.st)
        (eOSK e hm hf hf' hL hKK ⟨u.1.2.1.1, u.2.1⟩).1) u.1.1 : ℝ) : ℂ) • _ = _
  rw [e2]
  congr 1
  apply nestN_corr P Y.st lng π P' Y'.st lng' π' e1
  intro k
  exact ahat_acc e hm hf hf' hL hb hb' hcl hcl' hKK h π π' hπ ⟨u.1.2.1.2 k, u.2.2 k⟩

theorem ow_val (w : {w : OWord P Y.st lng // oSupp (cpass P Y lng) (.inr w) ⊆ K}) :
    oOpN P' Y'.st lng' π'
      (.inr (owE P' Y' lng' (I1WPass.rulePrim P' Y'.st) (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1)) =
    oOpN P Y.st lng π (.inr (owE P Y lng (I1WPass.rulePrim P Y.st) w.1)) := by
  have h1 := eOWK_oSub e hm hf hf' hL hb hb' hcl hcl' hKK w
  have e1 : ∀ x : OWord P' Y'.st lng', oOpN P' Y'.st lng' π'
      (.inr (owE P' Y' lng' (I1WPass.rulePrim P' Y'.st) x)) = wordOp P' Y' lng' π' (oSub P' Y'.st lng' x) :=
    fun x => rfl
  have e2 : ∀ x : OWord P Y.st lng, oOpN P Y.st lng π
      (.inr (owE P Y lng (I1WPass.rulePrim P Y.st) x)) = wordOp P Y lng π (oSub P Y.st lng x) :=
    fun x => rfl
  rw [e1, e2, h1]
  exact wordOp_corr e hm hf hf' hL hb hb' hcl hcl' hKK h π π' hπ ⟨oSub P Y.st lng w.1, (oword_in P K Y lng w.1).1 w.2⟩

/-- The pending names of the reorganised form, in normal form (`pendE` at the rule's primitives, after `reorg`). -/
def totN (P : Params) (X : State L) (lng : X.ord.idx → Prop) : Tot P X lng → PIdxN P X lng :=
  (Equiv.sumAssoc _ _ _).symm

theorem tot_val (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base)
    (y : {y : Tot P Y.st lng // qT P K Y lng y}) :
    pOpN P' Y'.st lng' π' (totN P' Y'.st lng'
      (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' y).1) =
      pOpN P Y.st lng π (totN P Y.st lng y.1) := by
  obtain ⟨y, hy⟩ := y
  rcases y with q | (i | w) | v
  · exact h.val.pend ⟨q, hy.1.trans hKK, hy.2⟩
  · have hg := oSupp_of_Q (QR K) (QR_sub K) hKK hb ⟨i, hy⟩
    have hbase : Y.st.part.phys (Weak.base Y.st i.1) ⊆ K := hy.2.1
    have hgg : Y.st.part.phys (Y.st.ord.entry i.1).book ⊆ K := (book_sub_base Y i.1).trans hbase
    have hx := eSelP_fst e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨i, hy⟩ hg
    have hp := hπ ⟨i.1, hg⟩ hgg
    have := PassW.r_eq e hm h.sv hb hb' hcl hcl' h ⟨i.1, hg⟩ hbase π π' lng lng'
      (hL ⟨i.1, hg⟩ i.2 hgg) hp.1 hp.2.1 hp.2.2
    show PX.FC.R P' Y'.st π' lng' _ = PX.FC.R P Y.st π lng i.1
    exact (congrArg (PX.FC.R P' Y'.st π' lng') hx).trans this
  · obtain ⟨m, ⟨⟨q, ws⟩, hm1, hr⟩⟩ := w
    obtain ⟨p, hp, h1⟩ := ePQ_val e hKK hbb hbb' ⟨q, hy.1⟩
    have hop : (Y'.st.pend.entry (ePQ e hKK hbb hbb' ⟨q, hy.1⟩).1).op = (Y.st.pend.entry q).op := by
      rw [h1]
      have := h.val.pend p
      rw [this]
      exact congrArg (fun q => (Y.st.pend.entry q).op) hp
    show ((((1 : ℝ) / m.factorial : ℝ) : ℝ) : ℂ) • nestN P' Y'.st lng' π'
        (Y'.st.pend.entry (ePQ e hKK hbb hbb' ⟨q, hy.1⟩).1).op
        (fun i => (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨ws i, hy.2 i⟩).1) =
      ((((1 : ℝ) / m.factorial : ℝ) : ℝ) : ℂ) • nestN P Y.st lng π (Y.st.pend.entry q).op ws
    congr 1
    exact nestN_corr P Y.st lng π P' Y'.st lng' π' hop _ _ (fun k =>
      ahat_acc e hm hf hf' hL hb hb' hcl hcl' hKK h π π' hπ ⟨ws k, hy.2 k⟩)
  · obtain ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm1, hr⟩⟩ := v
    have hg := oSupp_of_Q (QR K) (QR_sub K) hKK hb ⟨⟨i, hi⟩, hy.1⟩
    have hbase : Y.st.part.phys (Weak.base Y.st i) ⊆ K := hy.1.2.1
    have hgg : Y.st.part.phys (Y.st.ord.entry i).book ⊆ K := (book_sub_base Y i).trans hbase
    have hx := eSelP_fst e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨⟨i, hi⟩, hy.1⟩ hg
    have hp := hπ ⟨i, hg⟩ hgg
    have hl := hL ⟨i, hg⟩ hi hgg
    have hr' := PassW.r_eq e hm h.sv hb hb' hcl hcl' h ⟨i, hg⟩ hbase π π' lng lng' hl hp.1 hp.2.1 hp.2.2
    have hR : PX.FC.R P' Y'.st π' lng'
        (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨⟨i, hi⟩, hy.1⟩).1.1 =
        PX.FC.R P Y.st π lng i := (congrArg (PX.FC.R P' Y'.st π' lng') hx).trans hr'
    have hl' : lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨⟨i, hi⟩, hy.1⟩).1.1 ↔ lng i := by
      rw [hx]; exact hl
    show ((if lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨⟨i, hi⟩, hy.1⟩).1.1 then
          (1 : ℝ) / m.factorial else 1 / (m + 1).factorial : ℝ) : ℂ) •
        nestN P' Y'.st lng' π' (RN P' Y'.st lng' π'
          (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨⟨i, hi⟩, hy.1⟩).1.1)
        (fun k => (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨ws k, hy.2 k⟩).1) =
      ((if lng i then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial : ℝ) : ℂ) •
        nestN P Y.st lng π (RN P Y.st lng π i) ws
    have hnest := nestN_corr P Y.st lng π P' Y'.st lng' π' (F := RN P Y.st lng π i)
      (F' := RN P' Y'.st lng' π' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨⟨i, hi⟩, hy.1⟩).1.1)
      hR ws (fun k => (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨ws k, hy.2 k⟩).1) (fun k =>
        ahat_acc e hm hf hf' hL hb hb' hcl hcl' hKK h π π' hπ ⟨ws k, hy.2 k⟩)
    rw [hnest]
    by_cases hlg : lng i
    · simp only [hlg, hl'.2 hlg, ↓reduceIte]
    · simp only [hlg, mt hl'.1 hlg, ↓reduceIte]

end Acc

end QRLE.PassV
