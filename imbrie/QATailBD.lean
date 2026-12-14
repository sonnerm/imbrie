import imbrie.QATailHostInfo

/-! # Every frame above an exposed node preserves block diagonality in the projected interior -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}

theorem Trail.connector (d : Trail F γ ω L j i t τ σ q K)
    {after : List (QFClsTrS.Frame L)} {ν : QPBXT.SInfo L} {a : ℝ} {κ : Config L → Config L → ℝ}
    {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {n : ℕ} {nums : Fin n → QPBXTC.NumD L} {T : Fin n → Finset (Fin L)}
    {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L} {k : Fin n}
    (hq : q = steps fs ++ 1 :: (List.replicate k.val 1 ++ [0] ++ steps after))
    (hv : QFClsTrS.plugAll fs (.shell ν a κ S z w s n nums T u v (Function.update as k (QFClsTrS.plugAll after N))) ∈
      QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) : QFClsPin.BlkD K (QPBXTC.CLEx.lEvalC s) := by
  obtain ⟨y,hy,ha⟩ := d.host hq hv (by rw [QPBXTC.CLEx.lforgetC])
  have hp := ha.principal d.legal d.fail.1 hy
  rw [QPBXTC.CLEx.lforgetC, Principal] at hp
  have hs := hp cut _ (subs (Valid.path (valid hv))).1
  apply Seed.block hs
  apply Finset.disjoint_left.mpr
  intro x hx hm
  have h1 : ¬ q <+: steps fs ++ [0] := by
    rw [hq, List.prefix_append_right_inj, List.cons_prefix_cons]
    exact fun h => Nat.one_ne_zero h.1
  have h2 : ¬ (steps fs ++ [0]) <+: q := by
    rw [hq, List.prefix_append_right_inj, List.cons_prefix_cons]
    exact fun h => Nat.zero_ne_one h.1
  obtain ⟨coef,floor⟩ := ha.cost d.legal d.fail.1 hy
  have small := sibling_small d.legal d.fail d.occ d.exposed d.small coef h1 h2
    (Finset.mem_filter.mp hm).2 (d.sites x hx)
  have ht := ha.timed
  rw [QPBXTC.CLEx.lforgetC,Timed] at ht
  have hk := ht.2.2 k
  simp only [Function.update_self] at hk
  have le := (along hk).1
  rw [hc] at le
  have lb := d.gen _ (Nat.lt_succ_of_le le)
  exact (not_lt_of_ge (lb.trans (by exact_mod_cast floor))) small

theorem Trail.frames (d : Trail F γ ω L j i t τ σ q K) (hq : q = steps fs)
    (hv : QFClsTrS.plugAll fs N ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) : ∀ f ∈ fs, QFClsTrS.FrameBD K f := by
  intro f hf
  have h := d.kill hq hv hc _ hf
  cases f with
  | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hf
    rw [steps_append,steps_cons,offset,List.cons_append] at hq
    rw [plug_append,QFClsTrS.plugAll,QFClsTrS.Frame.plug] at hv
    exact d.connector hq hv hc
  | _ => exact h

end QATail
