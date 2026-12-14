import imbrie.QATailKill
import imbrie.QFClsR3S

/-! # The two outer frames of a positioned non-root row -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QFClsR3S

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ}
  {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}

theorem steps_pos (l : List (QFClsTrS.Frame L)) : steps l = posAll l := by
  have hf : @offset L = @QFClsR3S.Frame.slot L := by
    funext f
    cases f <;> rfl
  unfold steps posAll
  rw [hf]

structure Outer (L : ℕ) where
  ν : QPBXT.SInfo L
  a : ℝ
  κ : Config L → Config L → ℝ
  S : Finset (Fin L)
  z : Config L
  w : Config L
  n : ℕ
  nums : Fin n → QPBXTC.NumD L
  T : Fin n → Finset (Fin L)
  u : Fin n → Config L
  v : Fin n → Config L
  as : Fin n → QPBXTC.CLEx L
  R : Finset (Fin L)
  b : Config L
  b' : Config L

def Outer.top (o : Outer L) : QFClsTrS.Frame L := .sprin o.ν o.a o.κ o.S o.z o.w o.n o.nums o.T o.u o.v o.as
def Outer.next (o : Outer L) : QFClsTrS.Frame L := .un .offd o.R o.b o.b'

theorem descend {C : QPBXTCStop.CutFam F γ}
    (hτ : τ ∈ QPBXTCStop.ltYCx F γ C L ω j i t)
    (hq : posAll fs = [0,0] ++ q)
    (hn : τ = QFClsTrS.plugAll fs N) :
    ∃ (o : Outer L) (l : List (QFClsTrS.Frame L)), fs = o.top :: o.next :: l ∧
      q = steps l ∧ QFClsTrS.plugAll l N ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (C L ω j i t))
        (QPBXTCLink.rootE F γ L ω j i) := by
  rw [← steps_pos] at hq
  rw [hn] at hτ
  unfold QPBXTCStop.ltYCx QPBXTC.texShellAtC QPBXTC.rootC at hτ
  simp only [QPBXTC.labelingsC, List.mem_flatMap, List.mem_map] at hτ
  obtain ⟨w0, -, a0, ha0, f, hf, h⟩ := hτ
  obtain ⟨u, -, a, ha, rfl⟩ := ha0
  cases fs with
  | nil => simp [steps] at hq
  | cons r fs =>
    rw [steps_cons] at hq
    cases r with
    | un | wseed | wgen => simp [QFClsTrS.plugAll,QFClsTrS.Frame.plug] at h
    | sconn => simp [offset] at hq
    | sprin ν c κ S z w n nums T u' v as =>
      simp only [QFClsTrS.plugAll,QFClsTrS.Frame.plug,QPBXTC.CLEx.shell.injEq] at h
      have he := h.2.2.2.2.2.2.1
      rw [offset] at hq
      cases fs with
      | nil => simp [steps] at hq
      | cons r l =>
        cases r with
        | wseed | wgen | sprin | sconn => simp [QFClsTrS.plugAll,QFClsTrS.Frame.plug] at he
        | un k R b b' =>
          simp only [QFClsTrS.plugAll,QFClsTrS.Frame.plug,QPBXTC.CLEx.un.injEq] at he
          obtain ⟨rfl,_,_,_,rfl⟩ := he
          have ho : steps l = q := by simpa [steps_cons,offset,QRL6.ukOff] using hq
          exact ⟨⟨ν,c,κ,S,z,w,n,nums,T,u',v,as,R,b,b'⟩,l,rfl,ho.symm,ha⟩

end QATail
