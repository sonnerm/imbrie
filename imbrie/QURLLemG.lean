import imbrie.QURLSmear
import imbrie.FCRun
import imbrie.I1WTAgree

/-! # QURLLemG · Lemma G for the completed pass with gates one only at the cores near the records

Round QA, worker QURL (goal 8, `LocalG`; on upstream `a85c66f`). Log: `QU_RL_log.md` §7.

`wPassC_eq_gpassF_local`: the completed pass with (f3) equals the formal run's pass `gpassF` as soon as
every core MEETING the support set `S i` of some ordinary record has gate `1` (with the split
agreement, pairwise disjoint cores, each record's operator supported on `S i` and its shells reading the
plus label through `S i`). Cores of gate below one that meet no record's support set are allowed. The
proof is `QURLSmear.compPrim_local` at every record, then `I1WPrim.prim_ext`, `FC.cpassC_rulePrim`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX

namespace QURLLemG
open QURLSmear

variable {L : ℕ}

/-- **Lemma G with gates one only near the records**: if every ordinary record `i` of the state has a
set `S i` carrying its operator and the plus-dependence of its shells, and every core meeting some
`S i` has gate `1` (cores pairwise disjoint, split agreement), the completed pass IS the formal run's
pass `gpassF`. Cores of gate below one away from every record are allowed. -/
theorem wPassC_eq_gpassF_local (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L)
    (hs : I1TCover.SplitAgree par x.Y x.F x.gt)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (S : x.Y.st.ord.idx → Finset (Fin L))
    (hg : ∀ i, ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ S i).Nonempty → c.2 = 1)
    (hF : ∀ i, MFI.SupportedOn (S i) (x.Y.st.ord.entry i).op)
    (hA : ∀ i (t : ShellIx x.Y.st.aIdx), ∀ y ∉ S i, ∀ z,
      Weak.A W.P { x.Y.st with plus := flipAt y z } i t = Weak.A W.P { x.Y.st with plus := z } i t) :
    FC.wPassC par W x = I1JPass.gpassF W.P x.Y := by
  unfold FC.wPassC I1JPass.gpassF
  rw [I1WTAgree.compPrimT_eq _ hs]
  have e : I1WPrim.compPrim W.P (I1WPrim.coreUnits x.F x.gt) x.Y.st = I1WPass.rulePrim W.P x.Y.st :=
    I1WPrim.prim_ext
      (funext fun i => (compPrim_local W.P (S i) _ hd (hg i) x.Y.st i (hF i) (hA i)).1)
      (funext fun i => funext fun t =>
        (compPrim_local W.P (S i) _ hd (hg i) x.Y.st i (hF i) (hA i)).2 t)
  rw [e, FC.cpassC_rulePrim]

end QURLLemG
