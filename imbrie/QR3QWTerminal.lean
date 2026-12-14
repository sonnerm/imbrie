import imbrie.QPCodexTerminalScaleF3
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPCodexTerminalLive
import imbrie.QPCodexTerminalScale
import imbrie.QPLiveMSum
import imbrie.QPRun
import imbrie.QPT2Cover

/-! Paid whole-window terminal ledger for the generic F3 record. The terminal
port total here is not the complete encoder cost. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover
open QPBXT QPBXTC QPLiveM QPCodex
namespace QR3P.Terminal
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder} {L : ℕ}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => RuleFam.Pr F γ ω
local notation "X" k => St F γ ω L k
local notation "Y" => QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ
variable (hγ : (QXFinal3.F3g Crec P q).InRange γ)
include hγ
omit [QRPC.Adm Crec] in
theorem accepted_creation_le_reset_F3g (k : ℕ) (a : Weak.AccIx A (X k)) :
    19 * (F).par.a (k + 1) ≤ 20 * Weak.reset A (X k) a.1.1 := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hp : (A).Valid := SH.withRq_valid (F).bp h.valid
  have hs := (QUBxTreeRun.mem_sel A (QUBxTreeRun.accIx_sel A a)).1
  have hr := Weak.ashell_le_reset' A (X k) hp hs
  have hclock : (X k).k = k + 1 := QPKeys.clock F γ ω L k
  have hb : 19 / 20 * ((F).par.a (k + 1) : ℝ) ≤ ((A).ashell (X k).k : ℝ) := by
    rw [hclock]
    exact h.beta k
  have hh : 19 * ((F).par.a (k + 1) : ℝ) ≤ 20 * (Weak.reset A (X k) a.1.1 : ℝ) := by
    have : ((A).ashell (X k).k : ℝ) ≤ Weak.reset A (X k) a.1.1 := by exact_mod_cast hr
    linarith
  exact_mod_cast hh

omit [QRPC.Adm Crec] in
private theorem accepted_window_facts (hω : AJGood.UnitBox ω) (k : ℕ) (a : Weak.AccIx A (X k)) :
    let W := (sinfo A k ((F).runAt γ ω L k).1 a.1.1 a.1.2).S
    W.Nonempty ∧ QPBXFlow.hullLen (img W) ≤ 183 * Weak.tGrade A (X k) a.1.1 a.1.2 := by
  let W := (sinfo A k ((F).runAt γ ω L k).1 a.1.1 a.1.2).S
  have wf := QUWt.wf_runAt (QXFinal.legal_X P.densityBound hγ) hω L k
  have hb := QPBXTCRows.book_of_wf wf
  have ha := (Finset.mem_filter.mp (QUBxTreeRun.accIx_mem A a).2).2
  have hc : ((X k).part.phys (Weak.tBook (X k) a.1.1 a.1.2)).card ≤
      183 * Weak.tGrade A (X k) a.1.1 a.1.2 := by
    have hh : (((X k).part.phys (Weak.tBook (X k) a.1.1 a.1.2)).card : ℝ) ≤
        183 * (Weak.tGrade A (X k) a.1.1 a.1.2 : ℝ) := by
      have hconst : (A).Cph = 183 := rfl
      simpa only [Weak.Accepted, hconst] using ha
    exact_mod_cast hh
  have geo := (QPBXBitsInv.shell_facts A k ((F).runAt γ ω L k).1 (hb.ord a.1.1) hb.pos
    (QUBxTreeRun.accIx_shells A a) (R := fun _ => 183 * Weak.tGrade A (X k) a.1.1 a.1.2)
    le_rfl hc le_rfl).1
  exact ⟨geo.ne, geo.hull⟩

omit [QRPC.Adm Crec] in
theorem accepted_window_hull_le_tGrade_F3g (hω : AJGood.UnitBox ω) (k : ℕ) (a : Weak.AccIx A (X k)) :
    QPBXFlow.hullLen (img (sinfo A k ((F).runAt γ ω L k).1 a.1.1 a.1.2).S) ≤
      183 * Weak.tGrade A (X k) a.1.1 a.1.2 :=
  (accepted_window_facts hγ hω k a).2

omit [QRPC.Adm Crec] in
theorem accepted_hull_le_reset_F3g (hω : AJGood.UnitBox ω) (k : ℕ) (a : Weak.AccIx A (X k)) :
    19 * QPBXFlow.hullLen (img (sinfo A k ((F).runAt γ ω L k).1 a.1.1 a.1.2).S) ≤
      10797 * Weak.reset A (X k) a.1.1 := by
  have wf := QUWt.wf_runAt (QXFinal.legal_X P.densityBound hγ) hω L k
  have hHull := accepted_window_hull_le_tGrade_F3g hγ hω k a
  have hconn (z) (hz : z ∈ a.1.2.conns) : ((X k).atom z).grade ≤ (F).par.a (k + 1) := by
    obtain ⟨p, x, α, I, he⟩ := QUBxTreeRun.accIx_conn_pos A a hz
    have hlt : ((X k).atom z).grade < (A).a (X k).k := by
      simpa only [Atom.grade, he] using wf.j4.pos z p x α I he
    rw [QPKeys.clock] at hlt
    exact hlt.le
  have hsum : (a.1.2.conns.map fun z => ((X k).atom z).grade).sum ≤ 2 * (F).par.a (k + 1) := by
    have hlen := ShellIx.conns_length a.1.2
    generalize a.1.2.conns = l at hlen hconn
    match l, hlen, hconn with
    | [], _, _ => simp
    | [z], _, hz => simp; have := hz z (by simp); omega
    | [z, y], _, hz => simp; have := hz z (by simp); have := hz y (by simp); omega
    | _ :: _ :: _ :: _, he, _ => simp at he
  have hscale := accepted_creation_le_reset_F3g hγ k a
  unfold Weak.tGrade at hHull
  omega

variable {j : ℕ} (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
  (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx)
  (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t)
include hf

local notation "terms" => entriesOf true
  (shellLives (YRuleC.cut Y L ω j i t) true (j + 1) (texShellAtC F γ ω L j i t))

theorem terminal_hull_sum_F3g :
    (((terms).map fun e => QPBXFlow.hullLen (img e.1)).sum : ℝ) ≤ 10797 / 19 * grade F γ ω L j i := by
  have hn := @QPCodex.terminalSum_le_of_reset L F γ _ _ _ _
    (QXFinal.legal_X P.densityBound hγ) ω hf.1 j i t
    (QPBXTCLink.cutYO F γ (2 / 3) L ω j i t)
    (QPBXY.StopAt F γ (2 / 3) L ω j i)
    (QPBXTCCresFin.treeLink_F3Og hγ L ω j i t hf)
    (fun e => QPBXFlow.hullLen (img e.1)) 19 10797 (fun k _ a _ => accepted_hull_le_reset_F3g hγ hf.1 k a)
  change 19 * ((terms).map fun e => QPBXFlow.hullLen (img e.1)).sum ≤ 10797 * grade F γ ω L j i at hn
  have hr : 19 * (((terms).map fun e => QPBXFlow.hullLen (img e.1)).sum : ℝ) ≤
      10797 * grade F γ ω L j i := by exact_mod_cast hn
  linarith

/-- One entry contains independent input labels, targets and cursors for the
entry and exit ports. -/
structure PortInput where
  cursorIn : ℤ
  cursorOut : ℤ
  labelIn : ℤ → Bool
  labelOut : ℤ → Bool
  targetIn : Finset ℤ
  targetOut : Finset ℤ

def portCost (S : Finset (Fin L)) (p : PortInput) : ℕ :=
  QPBXFlow.winF (portOf p.cursorIn (chargeOf p.labelIn (img S) p.targetIn)) +
  QPBXFlow.winF (portOf p.cursorOut (chargeOf p.labelOut (img S) p.targetOut))

omit [QRPC.Adm Crec] hγ hf in
theorem portCost_le_hullLen (S : Finset (Fin L)) (p : PortInput) :
    portCost S p ≤ 2 * QPBXFlow.hullLen (img S) := by
  have h1 := QPBXFlow.winF_portOf_le p.cursorIn (QPBXFlow.chargeOf_sub p.labelIn (img S) p.targetIn)
  have h2 := QPBXFlow.winF_portOf_le p.cursorOut (QPBXFlow.chargeOf_sub p.labelOut (img S) p.targetOut)
  unfold portCost
  omega

omit [QRPC.Adm Crec] hγ hf in
theorem port_list_le : ∀ (es : List (Ent L)) (ps : List PortInput), es.length = ps.length →
    (((es.zip ps).map fun ep => portCost ep.1.1 ep.2).sum) ≤ 2 * ((es.map fun e => QPBXFlow.hullLen (img e.1)).sum)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | e :: es, p :: ps, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      have h1 := portCost_le_hullLen e.1 p
      have h2 := port_list_le es ps h
      omega

/-- The list of inputs is paired by position with the terminal occurrence list.
Thus equal entries may have different labels, targets and cursors. This ledger
counts two slot ports per occurrence, not the complete `costF3`. -/
theorem terminal_port_sum_F3g (ps : List PortInput) (hlen : (terms).length = ps.length) :
    ((((terms).zip ps).map fun ep => portCost ep.1.1 ep.2).sum : ℝ) ≤
      (2 * 10797 / 19 : ℝ) * grade F γ ω L j i := by
  have hn := port_list_le terms ps hlen
  have hr : (((((terms).zip ps).map fun ep => portCost ep.1.1 ep.2).sum : ℕ) : ℝ) ≤
      2 * ((((terms).map fun e => QPBXFlow.hullLen (img e.1)).sum : ℕ) : ℝ) := by
    exact_mod_cast hn
  have hh := terminal_hull_sum_F3g hγ i t hf
  linarith

end QR3P.Terminal
