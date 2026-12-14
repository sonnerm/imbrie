import imbrie.QPCodexTerminalScale
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPRun
import imbrie.QPT2Cover

/-! # Creation scales and window lengths of the physical terminal ledger

In F3 the reset of an accepted principal pays 19/20 of its creation
scale. The accepted booking has at most 183 sites per unit of shell
grade. At most two connector grades must be added to the principal
reset to obtain the shell grade. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover
open QPBXT QPBXTC

namespace QPCodex

variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder} {L : ℕ}

local notation "F" => QXFinal3.F3 P q
local notation "A" => RuleFam.Pr (QXFinal3.F3 P q) γ ω
local notation "X" k => St F γ ω L k
local notation "Y" => QPBXTCLink.YRuleF3CO (P := P) (q := q) γ

variable (hγ : (QXFinal3.F3 P q).InRange γ)
include hγ

/-- The tag of an accepted shell records the pass index. Its actual
state clock is one greater. At this clock the reset alone pays the floor. -/
theorem accepted_creation_le_reset_F3 (k : ℕ) (a : Weak.AccIx A (X k)) :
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

/-- At one accepted shell the interval screen and the two connector grades
bound the window hull in terms of the principal reset alone. -/
theorem accepted_hull_le_reset_F3 (hω : AJGood.UnitBox ω) (k : ℕ) (a : Weak.AccIx A (X k)) :
    19 * (QPBXT.ivOf (sinfo A k ((F).runAt γ ω L k).1 a.1.1 a.1.2).S).len ≤
      10797 * Weak.reset A (X k) a.1.1 := by
  let W := (sinfo A k ((F).runAt γ ω L k).1 a.1.1 a.1.2).S
  have wf := QUWt.wf_runAt (QXFinal.legal_X P.densityBound hγ) hω L k
  have hb := QPBXTCRows.book_of_wf wf
  have ha := (Finset.mem_filter.mp (QUBxTreeRun.accIx_mem A a).2).2
  have hc : ((X k).part.phys (Weak.tBook (X k) a.1.1 a.1.2)).card ≤
      183 * Weak.tGrade A (X k) a.1.1 a.1.2 := by
    have hh : (((X k).part.phys (Weak.tBook (X k) a.1.1 a.1.2)).card : ℝ) ≤
        183 * (Weak.tGrade A (X k) a.1.1 a.1.2 : ℝ) := by
      simpa only [Weak.Accepted, QPBXBitsInv.F3_Cph] using ha
    exact_mod_cast hh
  have geo := (QPBXBitsInv.shell_facts A k ((F).runAt γ ω L k).1 (hb.ord a.1.1) hb.pos
    (QUBxTreeRun.accIx_shells A a) (R := fun _ => 183 * Weak.tGrade A (X k) a.1.1 a.1.2)
    le_rfl hc le_rfl).1
  have hHull : (QPBXT.ivOf W).len ≤ 183 * Weak.tGrade A (X k) a.1.1 a.1.2 := by
    refine le_trans ?_ geo.hull
    have hne : W.Nonempty := geo.ne
    have hi := QPBXBitsGeo.ivOf_in hne (Finset.Subset.refl _)
    have hh := QPBXBitsGeo.hullLen_eq hne
    change (QPBXT.ivOf W).len ≤ QPBXFlow.hullLen (img W)
    unfold PP.Iv.len
    omega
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
  have hscale := accepted_creation_le_reset_F3 hγ k a
  change 19 * (QPBXT.ivOf W).len ≤ _
  unfold Weak.tGrade at hHull
  omega

variable {j : ℕ} (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
  (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx) (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)

include hf

local notation "terms" => entriesOf true
  (shellLives (YRuleC.cut Y L ω j i t) true (j + 1) (texShellAtC F γ ω L j i t))

/-- The sum of the actual creation scales of all non-fresh terminal occurrences,
including repeats, is at most 20/19 times the ordinary root grade. -/
theorem terminal_creation_sum_F3 :
    (((terms).map fun e => (F).par.a (e.2.1 + 1)).sum : ℝ) ≤ 20 / 19 * grade F γ ω L j i := by
  have hn := terminalSum_le_of_reset (QXFinal.legal_X P.densityBound hγ) hf.1 i t
    (QPBXTCCresFin.treeLink_F3O hγ L ω j i t hf)
    (fun e => (F).par.a (e.2.1 + 1)) 19 20 (fun k _ a _ => accepted_creation_le_reset_F3 hγ k a)
  change 19 * ((terms).map fun e => (F).par.a (e.2.1 + 1)).sum ≤ 20 * grade F γ ω L j i at hn
  have hr : 19 * (((terms).map fun e => (F).par.a (e.2.1 + 1)).sum : ℝ) ≤
      20 * grade F γ ω L j i := by exact_mod_cast hn
  linarith

/-- The sum of the physical window hull lengths of the same occurrences
is at most 10797/19 times the ordinary root grade. -/
theorem terminal_hull_sum_F3 :
    (((terms).map fun e => (QPBXT.ivOf e.1).len).sum : ℝ) ≤ 10797 / 19 * grade F γ ω L j i := by
  have hn := terminalSum_le_of_reset (QXFinal.legal_X P.densityBound hγ) hf.1 i t
    (QPBXTCCresFin.treeLink_F3O hγ L ω j i t hf)
    (fun e => (QPBXT.ivOf e.1).len) 19 10797 (fun k _ a _ => accepted_hull_le_reset_F3 hγ hf.1 k a)
  change 19 * ((terms).map fun e => (QPBXT.ivOf e.1).len).sum ≤ 10797 * grade F γ ω L j i at hn
  have hr : 19 * (((terms).map fun e => (QPBXT.ivOf e.1).len).sum : ℝ) ≤
      10797 * grade F γ ω L j i := by exact_mod_cast hn
  linarith

end QPCodex
