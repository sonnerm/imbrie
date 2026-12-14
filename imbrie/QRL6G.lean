import imbrie.QRL6C
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCLinkF3
import imbrie.QRL6
import imbrie.QPClsWin

/-! # QRL6G · the colleague shape of the root expressions (`QRL6C.RootShapeStmt`), proved for every family

Invariant `Inv e` on `CExP`: `ord`, `pend`, `atom` all satisfy `CS`. Start: notes over leaves. Pass: shells are
only formed by `cshExC` (a `CSh` shell, principal `.offd (e.ord i)`, connectors `e.atom`) and enter expressions
only as colleagues of words; seeds are `ord`, `pinch`, `offd`, `res`. Step: `conj`, table leaves. Then
`rootE = (texCAt …).ord i`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QRL6G

open QPBXTCLink QRL6 QPClsWin QRL6C

variable {L : ℕ}

structure Inv {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, CS (e.ord i)
  pend : ∀ q, CS (e.pend q)
  atom : ∀ a, CS (e.atom a)

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem csh_cshExC (h : Inv e) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    CSh (cshExC P j e c i t) :=
  CSh.shell (CS.offd (h.ord i)) fun _ => h.atom _

theorem csh_cshEx (h : Inv e) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    CSh (cshEx P j e i t) := csh_cshExC P j h _ i t

theorem cs_cresEx (i : Y.st.ord.idx) : CS (cresEx P j e i) := by
  unfold cresEx; exact CS.res

theorem cs_cseedEx (h : Inv e) (s : Weak.Seed P Y.st) : CS (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact CS.pinch (h.ord i)
  · exact CS.offd (h.ord i)
  · exact cs_cresEx P j i
  · exact h.ord i

theorem cs_cwordEx (h : Inv e) (w : Weak.Word P Y.st) : CS (cwordEx P j e w) :=
  CS.word (cs_cseedEx P j h _) fun _ => csh_cshEx P j h _ _

theorem inv_pass (h : Inv e) : Inv (e.pass P j) where
  ord := fun x => by
    show CS (CEx.note _ (cexPassOrd P j e x))
    refine CS.note ?_
    rcases x with i | w
    · exact h.ord i.1
    · exact cs_cwordEx P j h _
  pend := fun x => by
    show CS (CEx.note _ (cexPassPend P j e x))
    refine CS.note ?_
    rcases x with ((q | i | w | w) | z)
    · exact h.pend q
    · exact cs_cresEx P j i.1
    · exact cs_cwordEx P j h _
    · exact CS.word (h.pend _) fun _ => csh_cshEx P j h _ _
    · exact CS.word (cs_cresEx P j _) fun _ => csh_cshEx P j h _ _
  atom := fun x => by
    show CS (CEx.note _ (cexPassAtom P e x))
    refine CS.note ?_
    rcases x with a | i
    · exact h.atom a
    · exact CS.pinch (h.ord i.1)

end Pass

theorem inv_step {Z : GState L} {e : CExP Z} (g : GData Z) (h : Inv e) : Inv (e.step g) where
  ord := fun x => by
    show CS (CEx.note _ (cexStepOrd e g x))
    refine CS.note ?_
    rcases x with i | q
    · exact CS.conj (h.ord i)
    · exact CS.conj (h.pend q.1)
  pend := fun q => CS.note (CS.conj (h.pend q.1))
  atom := fun x => by
    show CS (CEx.note _ (cexStepAtom e g x))
    refine CS.note ?_
    rcases x with a | τ
    · exact h.atom a.1
    · exact CS.leaf

theorem inv_start (Y : GState L) : Inv (CExP.start Y) :=
  ⟨fun _ => CS.note CS.leaf, fun _ => CS.note CS.leaf, fun _ => CS.note CS.leaf⟩

theorem inv_texCW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) : ∀ j : ℕ, Inv (texCW P par D gate Y0 R0 j)
  | 0 => inv_start Y0
  | j + 1 => inv_step _ (inv_pass P j (inv_texCW P par D gate Y0 R0 j))

/-- **The colleague shape of the root expressions, every family.** -/
theorem rootShape (F : RuleFam) (γ : ℝ) : RootShapeStmt F γ := fun _ _ j i =>
  (inv_texCW _ _ _ _ _ _ j).ord i

theorem tagPF_shO {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) {x : List ℕ × SInfo L × KRow} (hx : x ∈ tagPF F γ ω τ)
    (hr : rootInfo τ ≠ some x.2.1) :
    ∃ q, x.1 = [0, 0] ++ q ∧ ShO (rootE F γ L ω j i) [] q x.2.1 :=
  QRL6C.tagPF_shO (rootShape F γ) hτ hx hr

end QRL6G
