import imbrie.QUZcVal
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPShell
import imbrie.I1RPAcc
import imbrie.I1RPSeeds
import imbrie.I1RPWords
import imbrie.I1RPPend
import imbrie.I1RPPass
import imbrie.I1RPVal
import imbrie.I1JPass
import imbrie.I1JRZ
import imbrie.I1QWord
import imbrie.QLPass
import imbrie.QLWords
import imbrie.I1QRZ
import imbrie.I1JIso

/-! # QUZcWords · values through one weak pass in zone form: the chain of `QLWords` (consumer (a))

Block `QUZc`, round D2. Log: `imbrie/QU_ZC_log.md`. Copies of `QLWords.Ahat_eAccK`, `val_owv`, `val_oword`,
`val_res`, `val_pwd`, `val_qword`, `eTot_val`, `passVal`, `passVal_near` with `QLPass.ValIn` replaced by
`QUZ.C.ValInZ` (`Zn`, `Zn'` the zones of the two states) and the callee `Ahat_shellE`/`R_eq` by its `Z`
twin. Nothing else changes: the statements, the names of the arguments and the proofs are upstream's.
Lemmas of `QLWords` that do not mention `ValIn` (`owOp`, `pwdOp`, `rz_op`, `seed_val`) are reused. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZ.C

open MBL ImbrieModel PX PX.PW I1RLDefs I1QNat I1RPShell I1RPAcc I1RPSeeds
  I1RPWords I1RPPend I1RPPass I1RPVal I1JPass I1JRZ I1QWord QLPass QLWords
open I1QRZ (SelT)
open I1JIso (embRZ entry_embRZ)

variable {L : ℕ}

section Two
variable {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

/-- **`QLWords.Ahat_eAccK`** in zone form. -/
theorem Ahat_eAccKZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValInZ P P' K e Zn Zn')
    (x : {x : AccIx P Y.st lng // Y.st.part.phys (tbX P Y.st lng x) ⊆ K}) :
    Weak.Ahat P' Y'.st (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.1
        (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.2 =
      Weak.Ahat P Y.st x.1.1.1 x.1.1.2 := by
  obtain ⟨g, hg, t, h1, h2, h3, h4⟩ := eAccK_val e hm hf hf' hL hb hb' hcl hcl' hKK x
  rw [h1, h2, h3, h4]
  exact Ahat_shellEZ e hm hb hb' hcl hcl' h g hg t

/-- **`QLWords.val_owv`** in zone form. -/
theorem val_owvZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValInZ P P' K e Zn Zn')
    (v : {v : WordT (OSeed P Y.st lng) (AccIx P Y.st lng) (fun s => sBook P Y.st lng s.1) (tbX P Y.st lng) //
      pOS P K Y lng v.2.1.1 ∧ ∀ i, pA P K Y lng (v.2.1.2 i)}) :
    owOp P' Y'.st lng' (eOWv e hm hf hf' hL hb hb' hcl hcl' hKK v).1 = owOp P Y.st lng v.1 := by
  have hg := oSupp_of_pOS hKK (⟨v.1.2.1.1, v.2.1⟩ : {s : OSeed P Y.st lng // pOS P K Y lng s})
  have h0 := eOSK_fst e hm hf hf' hL hKK ⟨v.1.2.1.1, v.2.1⟩ hg
  obtain ⟨hs1, hs2⟩ := seed_val v.1.2.1.1.1 (eOSK e hm hf hf' hL hKK ⟨v.1.2.1.1, v.2.1⟩).1.1
    (congrArg Prod.snd h0) v.1.2.1.1.2 (by
      rw [congrArg Prod.fst h0]
      exact h.val.ord ⟨v.1.2.1.1.1.1.1, hg⟩)
  show ((coef P' Y'.st lng' (eOSK e hm hf hf' hL hKK ⟨v.1.2.1.1, v.2.1⟩).1.1 v.1.1 : ℝ) : ℂ) •
      nest P' Y'.st lng' (sOp P' Y'.st lng' (eOSK e hm hf hf' hL hKK ⟨v.1.2.1.1, v.2.1⟩).1.1)
        (fun i => (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v.1.2.1.2 i, v.2.2 i⟩).1) =
    ((coef P Y.st lng v.1.2.1.1.1 v.1.1 : ℝ) : ℂ) • nest P Y.st lng (sOp P Y.st lng v.1.2.1.1.1) v.1.2.1.2
  rw [hs1, hs2, nest_eq _ v.1.2.1.2 _ (fun i =>
    Ahat_eAccKZ e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v.1.2.1.2 i, v.2.2 i⟩)]

/-- **`QLWords.val_oword`** in zone form. -/
theorem val_owordZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValInZ P P' K e Zn Zn')
    (w : {w : OWord P Y.st lng // oSupp (cpass P Y lng) (.inr w) ⊆ K}) :
    wOp P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1 = wOp P Y.st lng w.1.1 := by
  rw [wOp_oSub, wOp_oSub, eOWK_oSub]
  exact val_owvZ e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨oSub P Y.st lng w.1, (oword_in P K Y lng w.1).1 w.2⟩

/-- **`QLWords.val_res`** in zone form. -/
theorem val_resZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValInZ P P' K e Zn Zn')
    (i : {i : SelT P Y.st // QR K (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1))}) :
    R P' Y'.st lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' i).1.1 = R P Y.st lng i.1.1 := by
  have hg := oSupp_of_Q (QR K) (QR_sub K) hKK hb i
  rw [eSelP_fst e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' i hg]
  have hbase : Y.st.part.phys (Weak.base Y.st i.1.1) ⊆ K := i.2.2.1
  exact R_eqZ e hm hb hb' hcl hcl' h ⟨i.1.1, hg⟩ hbase
    (hL ⟨i.1.1, hg⟩ i.1.2 ((book_sub_base Y i.1.1).trans hbase))

/-- **`QLWords.val_pwd`** in zone form. -/
theorem val_pwdZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValInZ P P' K e Zn Zn')
    (v : {v : PWD P Y.st lng // QR K (Y.st.ord.entry v.2.1.1.1).anchor
      (Y.st.part.phys (Weak.base Y.st v.2.1.1.1)) ∧ ∀ i, pA P K Y lng (v.2.1.2 i)}) :
    pwdOp P' Y'.st lng' (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK v).1 = pwdOp P Y.st lng v.1 := by
  have hg := oSupp_of_Q (QR K) (QR_sub K) hKK hb
    (⟨v.1.2.1.1, v.2.1⟩ : {i : SelT P Y.st // QR K (Y.st.ord.entry i.1).anchor
      (Y.st.part.phys (Weak.base Y.st i.1))})
  have hbase : Y.st.part.phys (Weak.base Y.st v.1.2.1.1.1) ⊆ K := v.2.1.2.1
  have hl : lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).1.1 ↔
      lng v.1.2.1.1.1 := by
    rw [eSelP_fst e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩ hg]
    exact hL ⟨v.1.2.1.1.1, hg⟩ v.1.2.1.1.2 ((book_sub_base Y v.1.2.1.1.1).trans hbase)
  have hR := val_resZ e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v.1.2.1.1, v.2.1⟩
  show (((if lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).1.1 then
        1 / v.1.1.factorial else 1 / (v.1.1 + 1).factorial : ℝ) : ℝ) : ℂ) •
      nest P' Y'.st lng' (R P' Y'.st lng'
          (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).1.1)
        (fun i => (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v.1.2.1.2 i, v.2.2 i⟩).1) =
    (((if lng v.1.2.1.1.1 then 1 / v.1.1.factorial else 1 / (v.1.1 + 1).factorial : ℝ) : ℝ) : ℂ) •
      nest P Y.st lng (R P Y.st lng v.1.2.1.1.1) v.1.2.1.2
  rw [hR, nest_eq _ v.1.2.1.2 _ (fun i =>
    Ahat_eAccKZ e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v.1.2.1.2 i, v.2.2 i⟩)]
  by_cases hlg : lng v.1.2.1.1.1
  · simp only [hlg, hl.2 hlg, ↓reduceIte]
  · simp only [hlg, mt hl.1 hlg, ↓reduceIte]

/-- **`QLWords.val_qword`** in zone form. -/
theorem val_qwordZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValInZ P P' K e Zn Zn')
    (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base)
    (w : {w : QWord P Y.st lng // pQ K Y w.2.1.1 ∧ ∀ i, pA P K Y lng (w.2.1.2 i)}) :
    qOp P' Y'.st lng' (eQK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' w).1 = qOp P Y.st lng w.1 := by
  obtain ⟨p, hp, h1⟩ := ePQ_val e hKK hbb hbb' ⟨w.1.2.1.1, w.2.1⟩
  have hop : (Y'.st.pend.entry (ePQ e hKK hbb hbb' ⟨w.1.2.1.1, w.2.1⟩).1).op =
      (Y.st.pend.entry w.1.2.1.1).op := by
    rw [h1]
    have := h.val.pend p
    rw [this]
    exact congrArg (fun q => (Y.st.pend.entry q).op) hp
  show ((((1 : ℝ) / w.1.1.factorial : ℝ) : ℝ) : ℂ) • nest P' Y'.st lng'
        (Y'.st.pend.entry (ePQ e hKK hbb hbb' ⟨w.1.2.1.1, w.2.1⟩).1).op
        (fun i => (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨w.1.2.1.2 i, w.2.2 i⟩).1) =
    ((((1 : ℝ) / w.1.1.factorial : ℝ) : ℝ) : ℂ) • nest P Y.st lng (Y.st.pend.entry w.1.2.1.1).op w.1.2.1.2
  rw [hop, nest_eq _ w.1.2.1.2 _ (fun i =>
    Ahat_eAccKZ e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨w.1.2.1.2 i, w.2.2 i⟩)]

/-- **`QLWords.eTot_val`** in zone form. -/
theorem eTot_valZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValInZ P P' K e Zn Zn')
    (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base)
    (y : {y : Tot P Y.st lng // qT P K Y lng y}) :
    ((pendWZ P' Y'.st lng').entry ((reorg P' Y'.st lng').symm
        (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' y).1)).op =
      ((pendWZ P Y.st lng).entry ((reorg P Y.st lng).symm y.1)).op := by
  obtain ⟨y, hy⟩ := y
  rcases y with q | (i | w) | v
  · exact h.val.pend ⟨q, hy.1.trans hKK, hy.2⟩
  · exact val_resZ e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨i, hy⟩
  · exact val_qwordZ e hm hf hf' hL hb hb' hcl hcl' hKK h hbb hbb' ⟨w, hy⟩
  · have h1 : (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨.inr (.inr v), hy⟩).1 =
        .inr (.inr (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v, hy⟩).1) := rfl
    rw [h1, reorg_symm_pwd, reorg_symm_pwd, entry_embRZ, entry_embRZ, rz_op, rz_op,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact val_pwdZ e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v, hy⟩

/-- **`QLWords.passVal`** in zone form: Lemma RL (iv) for one weak pass, any refusal predicates agreeing
inside `K`; no global support field. -/
theorem passValZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y)
    (hY' : NearOK P' K K' Y') (hL : LocLng e P K lng lng') (h : ValInZ P P' K e Zn Zn') :
    ValAgree (passIsoC e hm hKK hY hY' hL) where
  atom := by
    rintro ⟨j | i, hj⟩
    · exact h.val.atom ⟨j, hj.trans hKK⟩
    · have hg : oSupp Y i.1 ⊆ K := (aSupp_prom P Y lng i).1 hj
      exact congrArg pinch (h.val.ord ⟨i.1, hg.trans hKK⟩)
  ord := by
    rintro ⟨i | w, hi⟩
    · exact h.val.ord ⟨i.1, hi.trans hKK⟩
    · exact val_owordZ e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK h ⟨w, hi⟩
  pend := by
    intro q
    have h1 := eTot_valZ e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK h hY.bb hY'.bb
      ⟨reorg P Y.st lng q.1, (psub_iff P K Y lng q.1).1 q.2⟩
    have h2 : (reorg P Y.st lng).symm (reorg P Y.st lng q.1) = q.1 := Equiv.symm_apply_apply _ _
    rw [h2] at h1
    exact h1

/-- **`QLWords.passVal_near`** in zone form: Lemma RL (iv) for one weak pass of the formal run with (f3). -/
theorem passVal_nearZ (hm : SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y) (hY' : NearOK P' K K' Y')
    (e : LocIso K' Y Y') (h : ValInZ P P' K e Zn Zn') : ValAgree (passIso_near hm hKK hY hY' e) :=
  passValZ e hm hKK hY hY' (locLng_F e hm hY.book hY'.book hY.clos hY'.clos) h

end Two

end QUZ.C
