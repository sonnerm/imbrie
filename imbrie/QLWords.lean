import imbrie.QLPass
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

/-! # QLWords · values through one weak pass: every class of name (Lemma RL (iv), stage 2)

Round QA, wave 2, prover FL. Log `QL_FL_log.md` §2.

**Source.** `formal_run.md` §7.2 Lemma RL clause (iv) for one weak pass of the formal run
(`I1JPass.cpass P Y lng`, `gpassF P Y = cpass P Y (IsLongF P Y.st)`). The correspondence of names is the one of
the metadata half, `I1RPPass.passIsoC` (`passIso_near` for (f3)); this file proves that it carries **equal
operators** for every class of name the pass produces whose support lies in the inner set `K`:

| class | Lean | value |
|---|---|---|
| ordinary words (seeds `W`, `g^d`, `g^off`) | `val_oword` | `c_m · [Â_{t_m}, … [Â_{t_1}, F₀]]` |
| residual of a selected principal (short or refused) | `val_res` | `g^off + [Â_g, D]`, resp. `F_g` |
| `R`-words and (ZN) words (through `I1JRZ.rz`) | `val_pwd`, `rz_op` | `c · [Â…, [Â, R_g]]` |
| `q`-words (words of old pending records) | `val_qword` | `(1/m!) · [Â…, [Â, q]]` |
| promotions, unselected records, old atoms and pending records | in `passVal` (as `I1RPVal`) | `pinch F_g`, unchanged |

**`passVal`**: `ValAgree (passIsoC e hm hKK hY hY' hL)` under `QLPass.ValIn P P' K e`;
**`passVal_near`**: the same for `passIso_near` (the pass of the formal run with (f3)). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QLWords

open MBL PX PX.PW I1RLDefs I1QNat I1RPShell I1RPAcc I1RPSeeds I1RPWords I1RPPend I1RPPass I1RPVal
  I1JPass I1JRZ QLPass

variable {L : ℕ}

/-! ## The operators of the words, on the reorganised word types -/

section One
variable (P : Params) (X : State L) (lng : X.ord.idx → Prop)

/-- The operator of an ordinary word, read on `oSub`. -/
def owOp (v : I1QWord.WordT (OSeed P X lng) (AccIx P X lng) (fun s => sBook P X lng s.1) (tbX P X lng)) : Op L :=
  ((coef P X lng v.2.1.1.1 v.1 : ℝ) : ℂ) • nest P X lng (sOp P X lng v.2.1.1.1) v.2.1.2

theorem wOp_oSub (w : OWord P X lng) : wOp P X lng w.1 = owOp P X lng (oSub P X lng w) := rfl

/-- The operator of a word of a selected record (`R`-words and (ZN) words together). -/
def pwdOp (v : PWD P X lng) : Op L :=
  (((if lng v.2.1.1.1 then 1 / v.1.factorial else 1 / (v.1 + 1).factorial : ℝ) : ℝ) : ℂ) •
    nest P X lng (R P X lng v.2.1.1.1) v.2.1.2

/-- **The operator of an `R`-word or of a (ZN) word is `pwdOp` of its reorganised form.** -/
theorem rz_op (x : RWord P X lng ⊕ ZWord P X lng) :
    (rzRec P X lng x).op = pwdOp P X lng (rz P X lng x) := by
  rcases x with ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hvs⟩, ws⟩, hm, hr⟩⟩, hk⟩ | z
  · cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res =>
      simp only [ValidSeed] at hvs
      have h : ¬ lng i := (Finset.mem_filter.1 hvs.1).2
      show (((1 / (m + 1).factorial : ℝ) : ℝ) : ℂ) • nest P X lng (R P X lng i) ws =
        (((if lng i then 1 / m.factorial else 1 / (m + 1).factorial : ℝ) : ℝ) : ℂ) •
          nest P X lng (R P X lng i) ws
      simp only [h, ↓reduceIte]
    | long =>
      simp only [ValidSeed] at hvs
      have h : lng i := (Finset.mem_filter.1 hvs.1).2
      show (((1 / m.factorial : ℝ) : ℝ) : ℂ) • nest P X lng (X.ord.entry i).op ws =
        (((if lng i then 1 / m.factorial else 1 / (m + 1).factorial : ℝ) : ℝ) : ℂ) •
          nest P X lng (R P X lng i) ws
      simp only [h, ↓reduceIte, R]
  · rfl

end One

/-- Ordinary seeds of the same kind over records with the same operator have the same operator and
coefficients. -/
theorem seed_val {X X' : State L} {Q Q' : Params} {l : X.ord.idx → Prop} {l' : X'.ord.idx → Prop}
    (s : Seed Q X l) (s' : Seed Q' X' l') (hk : s'.1.2 = s.1.2) (ho : PW.OrdKind s.1.2 = true)
    (hop : (X'.ord.entry s'.1.1).op = (X.ord.entry s.1.1).op) :
    sOp Q' X' l' s' = sOp Q X l s ∧ ∀ m, coef Q' X' l' s' m = coef Q X l s m := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  obtain ⟨⟨i', κ'⟩, hv'⟩ := s'
  simp only at hk ho hop
  subst hk
  cases κ' with
  | unsel => exact ⟨hop, fun _ => rfl⟩
  | diag => exact ⟨by show Weak.gd X' i' = Weak.gd X i; unfold Weak.gd; rw [hop], fun _ => rfl⟩
  | off => exact ⟨by show Weak.goff X' i' = Weak.goff X i; unfold Weak.goff Weak.gd; rw [hop], fun _ => rfl⟩
  | res => exact absurd ho (by simp [PW.OrdKind])
  | long => exact absurd ho (by simp [PW.OrdKind])

/-! ## Two states -/

section Two
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

/-- **The accepted shells inside `K` correspond with equal operators.** -/
theorem Ahat_eAccK (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValIn P P' K e)
    (x : {x : AccIx P Y.st lng // Y.st.part.phys (tbX P Y.st lng x) ⊆ K}) :
    Weak.Ahat P' Y'.st (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.1
        (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK x).1.1.2 =
      Weak.Ahat P Y.st x.1.1.1 x.1.1.2 := by
  obtain ⟨g, hg, t, h1, h2, h3, h4⟩ := eAccK_val e hm hf hf' hL hb hb' hcl hcl' hKK x
  rw [h1, h2, h3, h4]
  exact Ahat_shellE e hm hb hb' hcl hcl' h g hg t

/-- Values of the local words of the ordinary seeds. -/
theorem val_owv (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValIn P P' K e)
    (v : {v : I1QWord.WordT (OSeed P Y.st lng) (AccIx P Y.st lng) (fun s => sBook P Y.st lng s.1) (tbX P Y.st lng) //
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
    Ahat_eAccK e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v.1.2.1.2 i, v.2.2 i⟩)]

/-- **Values of the ordinary words inside `K`.** -/
theorem val_oword (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValIn P P' K e)
    (w : {w : OWord P Y.st lng // oSupp (cpass P Y lng) (.inr w) ⊆ K}) :
    wOp P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1 = wOp P Y.st lng w.1.1 := by
  rw [wOp_oSub, wOp_oSub, eOWK_oSub]
  exact val_owv e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨oSub P Y.st lng w.1, (oword_in P K Y lng w.1).1 w.2⟩

/-- **Values of the residuals of the selected principals whose base lies in `K`** (short or refused). -/
theorem val_res (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValIn P P' K e)
    (i : {i : I1QRZ.SelT P Y.st // QR K (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1))}) :
    R P' Y'.st lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' i).1.1 = R P Y.st lng i.1.1 := by
  have hg := oSupp_of_Q (QR K) (QR_sub K) hKK hb i
  rw [eSelP_fst e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' i hg]
  have hbase : Y.st.part.phys (Weak.base Y.st i.1.1) ⊆ K := i.2.2.1
  exact R_eq e hm hb hb' hcl hcl' h ⟨i.1.1, hg⟩ hbase
    (hL ⟨i.1.1, hg⟩ i.1.2 ((book_sub_base Y i.1.1).trans hbase))

/-- **Values of the words of the selected records inside `K`** (`R`-words and (ZN) words). -/
theorem val_pwd (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValIn P P' K e)
    (v : {v : PWD P Y.st lng // QR K (Y.st.ord.entry v.2.1.1.1).anchor
      (Y.st.part.phys (Weak.base Y.st v.2.1.1.1)) ∧ ∀ i, pA P K Y lng (v.2.1.2 i)}) :
    pwdOp P' Y'.st lng' (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK v).1 = pwdOp P Y.st lng v.1 := by
  have hg := oSupp_of_Q (QR K) (QR_sub K) hKK hb
    (⟨v.1.2.1.1, v.2.1⟩ : {i : I1QRZ.SelT P Y.st // QR K (Y.st.ord.entry i.1).anchor
      (Y.st.part.phys (Weak.base Y.st i.1))})
  have hbase : Y.st.part.phys (Weak.base Y.st v.1.2.1.1.1) ⊆ K := v.2.1.2.1
  have hl : lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).1.1 ↔
      lng v.1.2.1.1.1 := by
    rw [eSelP_fst e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩ hg]
    exact hL ⟨v.1.2.1.1.1, hg⟩ v.1.2.1.1.2 ((book_sub_base Y v.1.2.1.1.1).trans hbase)
  have hR := val_res e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v.1.2.1.1, v.2.1⟩
  show (((if lng' (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).1.1 then
        1 / v.1.1.factorial else 1 / (v.1.1 + 1).factorial : ℝ) : ℝ) : ℂ) •
      nest P' Y'.st lng' (R P' Y'.st lng'
          (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).1.1)
        (fun i => (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v.1.2.1.2 i, v.2.2 i⟩).1) =
    (((if lng v.1.2.1.1.1 then 1 / v.1.1.factorial else 1 / (v.1.1 + 1).factorial : ℝ) : ℝ) : ℂ) •
      nest P Y.st lng (R P Y.st lng v.1.2.1.1.1) v.1.2.1.2
  refine congrArg₂ (· • ·) ?_ ?_
  · by_cases hlg : lng v.1.2.1.1.1
    · simp only [hlg, hl.2 hlg, ↓reduceIte]
    · simp only [hlg, mt hl.1 hlg, ↓reduceIte]
  · rw [hR]
    exact nest_eq _ v.1.2.1.2 _ (fun i =>
      Ahat_eAccK e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v.1.2.1.2 i, v.2.2 i⟩)

/-- **Values of the `q`-words inside `K`.** -/
theorem val_qword (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValIn P P' K e)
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
    Ahat_eAccK e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨w.1.2.1.2 i, w.2.2 i⟩)]

/-- **Values of the reorganised pending records inside `K`.** -/
theorem eTot_val (e : LocIso K' Y Y') (hm : SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (hKK : K ⊆ K') (h : ValIn P P' K e)
    (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base)
    (y : {y : Tot P Y.st lng // qT P K Y lng y}) :
    ((pendWZ P' Y'.st lng').entry ((reorg P' Y'.st lng').symm
        (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' y).1)).op =
      ((pendWZ P Y.st lng).entry ((reorg P Y.st lng).symm y.1)).op := by
  obtain ⟨y, hy⟩ := y
  rcases y with q | (i | w) | v
  · exact h.val.pend ⟨q, hy.1.trans hKK, hy.2⟩
  · exact val_res e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨i, hy⟩
  · exact val_qword e hm hf hf' hL hb hb' hcl hcl' hKK h hbb hbb' ⟨w, hy⟩
  · have h1 : (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨.inr (.inr v), hy⟩).1 =
        .inr (.inr (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v, hy⟩).1) := rfl
    rw [h1, reorg_symm_pwd, reorg_symm_pwd, I1JIso.entry_embRZ, I1JIso.entry_embRZ, rz_op, rz_op,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact val_pwd e hm hf hf' hL hb hb' hcl hcl' hKK h ⟨v, hy⟩

/-- **Lemma RL (iv) for one weak pass, any refusal predicates agreeing inside `K`**: the correspondence of
`I1RPPass.passIsoC` carries equal operators for every atom, ordinary record and pending record inside `K`. -/
theorem passVal (e : LocIso K' Y Y') (hm : SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y)
    (hY' : NearOK P' K K' Y') (hL : LocLng e P K lng lng') (h : ValIn P P' K e) :
    ValAgree (passIsoC e hm hKK hY hY' hL) where
  atom := by
    rintro ⟨j | i, hj⟩
    · exact h.val.atom ⟨j, hj.trans hKK⟩
    · have hg : oSupp Y i.1 ⊆ K := (aSupp_prom P Y lng i).1 hj
      exact congrArg pinch (h.val.ord ⟨i.1, hg.trans hKK⟩)
  ord := by
    rintro ⟨i | w, hi⟩
    · exact h.val.ord ⟨i.1, hi.trans hKK⟩
    · exact val_oword e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK h ⟨w, hi⟩
  pend := by
    intro q
    have h1 := eTot_val e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK h hY.bb hY'.bb
      ⟨reorg P Y.st lng q.1, (psub_iff P K Y lng q.1).1 q.2⟩
    have h2 : (reorg P Y.st lng).symm (reorg P Y.st lng q.1) = q.1 := Equiv.symm_apply_apply _ _
    rw [h2] at h1
    exact h1

/-- **Lemma RL (iv) for one weak pass of the formal run with (f3).** -/
theorem passVal_near (hm : SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y) (hY' : NearOK P' K K' Y')
    (e : LocIso K' Y Y') (h : ValIn P P' K e) : ValAgree (passIso_near hm hKK hY hY' e) :=
  passVal e hm hKK hY hY' (locLng_F e hm hY.book hY'.book hY.clos hY'.clos) h

end Two

end QLWords
