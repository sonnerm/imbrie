import imbrie.QATailGenRun
import imbrie.QATailTrail

/-! # All the off-path operands at a word frame are block diagonal in the interior -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}

theorem Trail.aligned {a : QPBXTC.CLEx L} {p : List ℕ}
    (d : Trail F γ ω L j i t τ σ q K)
    (hq : q = steps fs ++ p)
    (hv : QFClsTrS.plugAll fs a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i)) :
    ∃ y, QUY1Tree.sub T₀ (steps fs) = some y ∧
      Aligned (Seed.Born F γ ω L j σ.clock ((F.Pr γ ω).a (σ.clock+1)) K)
        y (QPBXTC.CLEx.lforgetC a) ∧ Live y := by
  have ht := Seed.root d.legal d.fail d.nopre d.inside
    (show (F.Pr γ ω).a (σ.clock+1) ≤ (F.Pr γ ω).a (σ.clock+2) from
      (SH.withRq_valid F.bp d.legal.valid).a_mono.monotone (Nat.le_succ _))
  rw [← forget _ _ _ hv] at ht
  obtain ⟨b,iv,x,pr,cs,g,hsub,_⟩ := QAOrigin.origin F γ ω L d.occ d.exposed
  rw [hq] at hsub
  exact Aligned.path (.inl ht) (QRL6V2CLink.sub_snoc (i := 0) hsub rfl)

variable {a : ℝ} {b : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin b → Finset (Fin L)} {u v : Fin b → Config L} {as : Fin b → QPBXTC.CLEx L}
    {r : Fin b} {after : List (QFClsTrS.Frame L)}

theorem Trail.wseed (d : Trail F γ ω L j i t τ σ q K)
    (hq : q = steps fs ++ 0 :: steps after)
    (hv : QFClsTrS.plugAll fs (.word a S z w (QFClsTrS.plugAll after N) b T u v as) ∈
      QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) :
    QFClsTrS.FrameBD K (.wseed a S z w b T u v as) := by
  obtain ⟨y,hy,he,hl⟩ := d.aligned hq hv
  rw [QPBXTC.CLEx.lforgetC] at he
  obtain ⟨n,sk,iv,x,ys,gs,rfl,_,hw⟩ := in_word he hl
  have hn := hw.in_seed (fs := after) (N := N) rfl
  rw [hc] at hn
  have hs := subs (Valid.path (valid hv))
  intro k
  refine d.gen_block (hw.info d.legal d.fail.1 hy k) ?_ hn (hs.2 k)
  rw [hq]
  exact seed_disjoint

theorem Trail.wgen (d : Trail F γ ω L j i t τ σ q K)
    (hq : q = slot (steps fs) r.val ++ steps after)
    (hv : QFClsTrS.plugAll fs (.word a S z w s b T u v (Function.update as r (QFClsTrS.plugAll after N))) ∈
      QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) :
    QFClsTrS.FrameBD K (.wgen a S z w s b T u v as r) := by
  have hq' : q = steps fs ++ 1 :: (List.replicate r.val 2 ++ steps after) := by
    simp only [hq,slot,List.append_assoc,List.cons_append]
  refine ⟨passive_seed d.legal d.fail d.occ d.exposed d.nopre d.small d.seed d.sites hq' hv hc, ?_⟩
  obtain ⟨y,hy,he,hl⟩ := d.aligned hq' hv
  rw [QPBXTC.CLEx.lforgetC] at he
  obtain ⟨n,sk,iv,x,ys,gs,rfl,_,hw⟩ := in_word he hl
  have eq : QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll after N) =
      QPBXTC.CLEx.lforgetC (Function.update as r (QFClsTrS.plugAll after N) r) := by
    rw [Function.update_self]
  have hn := hw.in_generator (r := r) eq
  rw [hc] at hn
  have hstart := hw.starts (r := r) eq
  have hs := subs (Valid.path (valid hv))
  intro k hk
  have hi := hw.info d.legal d.fail.1 hy k
  have hm : Valid (QPBXTC.stdPlanC cut) (Function.update as r (QFClsTrS.plugAll after N) k) := hs.2 k
  simp only [Function.update_of_ne hk] at hi hm
  refine d.gen_block hi ?_ hn hm
  rw [hq]
  exact slots_disjoint (fun e => hk (Fin.ext e.symm)) hstart

end QATail
