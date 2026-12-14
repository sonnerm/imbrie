import imbrie.QAEncoderReach
import imbrie.QR3QWTerminal
import imbrie.QPBXTermsC
import imbrie.QPBXFlowWin

/-! # Simultaneous width bounds at selected shells

At a shell, one can spend the hull of its entire local reach, including
opaque changes in every connector, or continue down the principal. The
connectors keep their own budgets in both cases. All choices inside a
word are independent. This also treats the first shells of connectors,
where a ledger that only counts non-fresh entries cannot be used.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX QPBXTC QPBXFlow QR3P

namespace QAEncoder.Reserve
variable {L : ℕ}

theorem hull_mono {D E : Finset ℤ} (h : D ⊆ E) : hullLen D ≤ hullLen E := by
  rw [← QPBXEncF.winF_portOf 0]
  exact winF_portOf_le 0 h

/-- Maximum over compatible labellings. No path consistency is required. -/
def width (U : Finset ℤ) (cut : QPBXM.Note L → Bool) (e : CEx L) : ℕ :=
  (labelingsC (stdPlanC cut) e).toFinset.sup (fun a => hullLen (loc U a.toL))

def fund (U : Finset ℤ) (cut : QPBXM.Note L → Bool) : CEx L → ℕ
  | .tex _ | .leaf .. | .res .. => 0
  | .pinch e | .offd e | .conj _ e => fund U cut e
  | .note m e => if cut m then 0 else fund U cut e
  | .word _ e _ es => fund U cut e + ∑ k, fund U cut (es k)
  | s@(.shell _ _ _ e _ _ es) =>
    max (width U cut s) (fund U cut e) + ∑ k, fund U cut (es k)

def total (U : Finset ℤ) : CLEx L → ℕ
  | .opq _ => 0
  | .un _ _ _ _ a => total U a
  | .word _ _ _ _ a _ _ _ _ as => total U a + ∑ i, total U (as i)
  | s@(.shell _ _ _ _ _ _ a _ _ _ _ _ as) =>
    max (hullLen (loc U s.toL)) (total U a) + ∑ i, total U (as i)

theorem total_le (U : Finset ℤ) (cut : QPBXM.Note L → Bool) :
    ∀ e, ∀ a ∈ labelingsC (stdPlanC cut) e, total U a ≤ fund U cut e
  | .tex _, _, h | .leaf .., _, h | .res .., _, h => by
    obtain rfl := List.mem_singleton.mp h; exact Nat.le_refl _
  | .offd e, _, h | .pinch e, _, h | .conj _ e, _, h => by
    obtain ⟨_, _, b, he, rfl⟩ := QPBXLabInj.mem_unItems h
    exact total_le U cut e b he
  | .note m e, _, h => by
    rw [labelingsC] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact Nat.zero_le _
    · rename_i hn
      obtain ⟨_, _, b, he, rfl⟩ := QPBXLabInj.mem_unItems h
      rw [fund, ite_eq_right (show ¬cut m = true from hn)]
      exact total_le U cut e b he
  | .word _ e _ es, _, h => by
    obtain ⟨_, _, _, _, _, _, he, _, hes, rfl⟩ := QPBXLabInj.mem_labelingsC_word h
    exact Nat.add_le_add (total_le U cut e _ he)
      (sum_le_sum fun i _ => total_le U cut (es i) _ (hes i))
  | .shell σ cc κ e m nums es, a, h => by
    have hh : hullLen (loc U a.toL) ≤ width U cut (.shell σ cc κ e m nums es) :=
      le_sup (f := fun x : CLEx L => hullLen (loc U x.toL)) (List.mem_toFinset.mpr h)
    obtain ⟨_, _, _, _, _, _, he, _, hes, rfl⟩ := QPBXLabInj.mem_labelingsC_shell h
    exact Nat.add_le_add (max_le_max hh (total_le U cut e _ he))
      (sum_le_sum fun i _ => total_le U cut (es i) _ (hes i))

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q
local notation "A" => QPRun.RuleFam.Pr F γ ω
local notation "X" k => QPT2Cover.St F γ ω L k

theorem accepted_book (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    (k : ℕ) (a : Weak.AccIx A (X k)) :
    19 * hullLen (QPBXT.img ((X k).part.phys (Weak.tBook (X k) a.1.1 a.1.2))) ≤
      10797 * Weak.reset A (X k) a.1.1 := by
  have hl := QXFinal.legal_X P.densityBound hγ
  have wf := QUWt.wf_runAt hl hω L k
  have hb := QPBXTCRows.book_of_wf wf
  have ht := QUBxTreeRun.accIx_shells A a
  have hb' := I1MSupp.tBook_booking (hb.ord a.1.1) (fun x hx => (hb.pos x hx).2) ht
  have hcard : ((X k).part.phys (Weak.tBook (X k) a.1.1 a.1.2)).card ≤
      183 * Weak.tGrade A (X k) a.1.1 a.1.2 := by
    have ha := (Finset.mem_filter.mp (QUBxTreeRun.accIx_mem A a).2).2
    have hc : (A).Cph = 183 := rfl
    unfold Weak.Accepted at ha
    rw [hc] at ha
    exact_mod_cast ha
  have hw : hullLen (QPBXT.img ((X k).part.phys (Weak.tBook (X k) a.1.1 a.1.2))) ≤
      183 * Weak.tGrade A (X k) a.1.1 a.1.2 :=
    QPBXBitsInv.hull_le_of_interval ((X k).part.phys_interval hb') hcard
      ((X k).part.phys_nonempty hb'.1) (Subset.refl _)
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
  have hscale := Terminal.accepted_creation_le_reset_F3g hγ k a
  unfold Weak.tGrade at hw
  omega

theorem accepted_width (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    (U : Finset ℤ) (cut : QPBXM.Note L → Bool) (k : ℕ) (a : Weak.AccIx A (X k)) :
    19 * width U cut (cshellEx A k (texCAt F γ ω L k) a) ≤
      10797 * Weak.reset A (X k) a.1.1 := by
  have hl := QXFinal.legal_X P.densityBound hγ
  refine le_trans (Nat.mul_le_mul_left _ ?_) (accepted_book hγ hω k a)
  refine Finset.sup_le fun b h => ?_
  exact hull_mono (Reach.accepted_loc hl hω k a (List.mem_toFinset.mp h) U)

end QAEncoder.Reserve
