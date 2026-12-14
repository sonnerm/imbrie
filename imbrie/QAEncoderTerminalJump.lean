import imbrie.QAEncoderResets
import imbrie.QAEncoderReserve

/-! # Terminal connector jumps

The only connectors whose incoming jump may straddle the reading
window are attached to a principal with no tracked site. The maximum
in the reservation then pays for that shell while the terminal
principal contributes no connector charges at all.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Launch
variable {L m : ℕ}
variable (root : QPBXTC.CLEx L) (cells : QPCodex.CellRule.Cells L) (g : QPBXEncF.Gd) (pl : Config L)

def terminal (p : List ℕ) : ℕ :=
  if Protected root cells g pl p then 0 else (jumpHull root.toL cells g p).card

theorem terminal_le {p : List ℕ} {a : QPBXT.LEx L} (ht : QPBXEncG.atP root.toL p = some a)
    {W : Finset ℤ} (hw : QPBXEncF.usubF a ⊆ W) :
    terminal root cells g pl p ≤ QPBXFlow.hullLen W := by
  unfold terminal
  split
  · exact Nat.zero_le _
  · rw [jump_hull,QREBGuide.hullLen_eq_card]
    apply card_le_card
    apply hull_mono
    simp only [jumpSites,ht]
    exact inter_subset_right.trans hw

private theorem silent {a : QPBXTC.CLEx L} {p : List ℕ} (ht : QPBXEncG.atP root.toL p = some a.toL)
    (hn : QPBXEncF.usubF a.toL = ∅) (hr : Ready a) :
    ∑ q ∈ addresses a p, terminal root cells g pl q = 0 := by
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨b,hb,_,_⟩ := envelop root.toL cells g a p ht hr q hq
  obtain ⟨k,rfl⟩ := (show p <+: q from by
    obtain ⟨_,he⟩ := descends _ _ _ hq
    exact (List.prefix_append _ _).trans he)
  rw [QPBXEncG.atP_append _ _ _ _ ht] at hb
  apply Nat.eq_zero_of_le_zero
  rw [← QPBXEncFChk.hullLen_empty]
  refine terminal_le _ _ _ _ ((QPBXEncG.atP_append _ _ _ _ ht).trans hb) ?_
  rw [← hn]
  exact tracked _ _ hb

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

section Capped
variable (hγ : ((QXFinal3.F3g Crec P q)).InRange γ) {i : (QPT2Cover.St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St (QXFinal3.F3g Crec P q) γ ω L j).aIdx} (hf : QPT2Cover.CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO (QXFinal3.F3g Crec P q) γ (2/3) L ω j i t)) (QPBXTC.texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t))

include hγ hf hτ

theorem terminal_sum : ∀ (a : QPBXTC.CLEx L) (p : List ℕ) (o : Bool) (J : Finset ℤ) (u v : Config L),
    atC τ p = some a → QPBXTCStruct.CLT (QPBXTCStruct.RunSh F γ ω L) a → Thread.Slots a → Ready a →
    Thread.Clipped pl a → Thread.Witness a o J (Trace.focus g p) u v →
    ∑ q ∈ addresses a p, terminal τ cells g pl q ≤ 2 * Reserve.total (QPBXEncF.usubF τ.toL) a
  | .opq _, _, _, _, _, _, _, _, _, _, _, _ => by simp [addresses]
  | .un _ _ _ _ a, p, _, _, _, _, ht, hl, hs, hr, hc, h => by
    obtain ⟨_,_,_,_,_,h⟩ := h
    rw [Trace.focus_child] at h
    refine terminal_sum a _ _ _ _ _ ?_ hl.2 hs.2 hr hc h
    rw [atC_append _ _ _ ht,atC,atC_nil]
  | .word cc S₀ z₀ z₀' a m S z z' as, p, _, _, _, _, ht, hl, hs, hr, hc, h => by
    obtain ⟨_,_,_,_,_,h,hk⟩ := h
    rw [Trace.focus_child] at h
    rw [word_sum,Reserve.total,Nat.mul_add,mul_sum]
    refine Nat.add_le_add (terminal_sum a _ _ _ _ _ ?_ hl.1 hs.2.1 hr.1 hc.1 h) ?_
    · rw [atC_append _ _ _ ht,atC,atC_nil]
    · refine sum_le_sum fun i _ => ?_
      have hi := hk i
      rw [Trace.focus_child] at hi
      refine terminal_sum (as i) _ _ _ _ _ ?_ (hl.2 i) (hs.2.2 i).2.2 (hr.2 i) (hc.2 i) hi
      simp only [atC_append _ _ _ ht,atC,i.isLt,↓reduceDIte,atC_nil]
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, p, o, J, u, v, ht, hl, hs, hr, hc, h => by
    have h₀ := h.2.2.2.1
    rw [Trace.focus_child,Trace.focus_child,List.append_assoc] at h₀
    have hp : atC τ (p ++ [0,0]) = some a := by
      rw [atC_append _ _ _ ht,atC,atC_nil]
    have hq (k : Fin m) : atC τ (p ++ [k.val+1]) = some (as k) := by
      simp only [atC_append _ _ _ ht,atC,k.isLt,↓reduceDIte,atC_nil]
    rw [shell_sum,sum_add_distrib,← Nat.add_assoc,Reserve.total,Nat.mul_add,mul_sum]
    refine Nat.add_le_add ?_ (sum_le_sum fun k _ => ?_)
    · by_cases hn : QPBXEncF.usubF a.toL = ∅
      · rw [silent _ _ _ _ (shadow _ _ hp) hn hr.1,zero_add]
        let W := QR3P.loc (QPBXEncF.usubF τ.toL) (QPBXTC.CLEx.shell σ cc κ S₀ z₀ z₀' a m nums S z z' as).toL
        have hsub (k : Fin m) : QPBXEncF.usubF (as k).toL ⊆ W := by
          refine (QR3P.usubF_sub_loc (QPBXEncF.usubF τ.toL) _).trans ?_
          simp only [W,QPBXTC.CLEx.toL,QR3P.loc]
          exact subset_union_right.trans ((subset_biUnion_of_mem
            (fun i => QPBXT.img (S i) ∪ QR3P.loc (QPBXEncF.usubF τ.toL) (as i).toL) (mem_univ k)).trans subset_union_right)
        obtain ⟨_,_,z,_,_,he,_⟩ := hl.1.2
        have hm : m ≤ 2 := he.le.trans (ShellIx.conns_length z)
        refine le_trans (sum_le_sum fun k _ => terminal_le _ _ _ _ (shadow _ _ (hq k)) (hsub k)) ?_
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        exact Nat.mul_le_mul hm (le_max_left _ _)
      · have hz (k : Fin m) : terminal τ cells g pl (p ++ [k.val+1]) = 0 := by
          rw [terminal,ite_eq_left (protected_connector cells g pl hγ hf hτ ht hs hc h hn k (hr.2 k).1)]
        simp only [hz,sum_const_zero,add_zero]
        exact (terminal_sum a _ _ _ _ _ hp hl.2.1 hs.2.1 hr.1 hc.1 h₀).trans
          (Nat.mul_le_mul_left _ (le_max_right _ _))
    · obtain ⟨_,_,_,hk⟩ := h.2.2.2.2 k
      rw [Trace.focus_child] at hk
      exact terminal_sum (as k) _ _ _ _ _ (hq k) (hl.2.2 k) (hs.2.2 k).2.2
        (hr.2 k).2 (hc.2 k).1 hk

end Capped

end QAEncoder.Launch
