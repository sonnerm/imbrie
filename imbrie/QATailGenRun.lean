import imbrie.QATailSlots
import imbrie.QATailGenSites
import imbrie.QUBxTree
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QFClsTrS
import imbrie.QATailFrames

/-! # Every generator of an exposed word has the same creation clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RP QUBxTree QPT2Cover QPBXTC

namespace QATail.Seed
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ} {K : Finset (Fin L)}
  {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
local notation "T₀" => QPBXY.rootT F γ L ω j i
open QFClsTrS CLEx
variable {c m : ℕ}

def Before (d : ℕ → Op L) : AT → CEx L → Prop
  | .word k .., .word _ s _ _ => ∃ n < k, Timed d n s
  | _, _ => True

theorem ordinary_time (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L n : ℕ)
    (s : Weak.Seed (F.Pr γ ω) (St F γ ω L n)) :
    Timed (turn F γ ω L) n (cseedEx (F.Pr γ ω) n (texCAt F γ ω L n) s) := by
  have ht := at_run F γ ω L n
  unfold cseedEx
  split
  · exact ht.ord _
  · exact ht.ord _
  · exact ht.ord _
  · trivial
  · exact ht.ord _

theorem Born.before {t : AT} {e : CEx L} (hw : Born F γ ω L j c m K t e) :
    Before (turn F γ ω L) t e := by
  have hk : ∀ n, n < (St F γ ω L n).k := by
    intro n
    have he : (St F γ ω L n).k = 1 + n := runStW_clock _ _ _ _ _ _ n
    omega
  cases hw with
  | @ord n _ w => exact ⟨n,hk n,ordinary_time F γ _ L n w.2.1.1⟩
  | @pend n _ w _ => exact ⟨n,hk n,(at_run F γ _ L n).pend w.seed⟩
  | @zero n _ z => exact ⟨n,hk n,True.intro⟩

variable {d x b : ℕ} {sk : SK} {iv : Finset ℕ} {ys gs : AT}
    {a : ℝ} {s : CEx L} {sh : Fin b → CEx L}

theorem Born.in_seed {fs : List (Frame L)} {N : CLEx L}
    (hw : Born F γ ω L j c m K (.word d sk iv x ys gs) (.word a s b sh))
    (hpath : lforgetC (plugAll fs N) = s) : clock (lforgetC N) < d := by
  obtain ⟨n,hn,ht⟩ := hw.before
  rw [← hpath] at ht
  exact lt_of_le_of_lt (along ht).1 hn

theorem Born.info {p : List ℕ}
    (hw : Born F γ ω L j c m K (.word d sk iv x ys gs) (.word a s b sh))
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hp : QUY1Tree.sub T₀ p = some (.word d sk iv x ys gs)) (r : Fin b) :
    Info (St F γ ω L j) T₀ (slot p r.val) (sh r) ((F.Pr γ ω).ashell d) := by
  obtain ⟨n,hn,rfl,y,he,t,ht⟩ := hw.gens r
  rw [he]
  apply generator_info h hω hn y (d := t)
  rw [slot, QUY1Tree.sub_append, hp]
  exact ht

theorem Born.starts {fs : List (Frame L)} {N : CLEx L} {r : Fin b}
    (hw : Born F γ ω L j c m K (.word d sk iv x ys gs) (.word a s b sh))
    (hpath : lforgetC (plugAll fs N) = sh r) : Starts (steps fs) := by
  obtain ⟨n,hn,_,y,he,-⟩ := hw.gens r
  rw [he,cshellEx,cshEx,cshExC] at hpath
  exact starts_shell hpath

end QATail.Seed
