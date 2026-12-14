import imbrie.ext.heavy_tail.Background
import imbrie.ext.heavy_tail.Numerics

/-!
# Intervals of the chain with frozen sites

`hamI ω o n fl fr N` is the Hamiltonian of the sites `o, …, o+n-1` in the frame where all
fields point along `z`, with the transverse part of the bond operator switched off

* at the left end if `fl`, at the right end if `fr`, and
* at every site frozen at scale `N`.

A flagged right end carries a spare uniform variable as its field instead of its own field:
that site is shared with the interval to its right, which carries the true field.

`hamS` is the bounded surrogate of `hamI ω o n fl fr n`: the heavy part of the field is
removed at the sites frozen at scale `n`.
-/

open MBL Matrix MeasureTheory

noncomputable section

namespace HeavyTail

open WeakLink (Disorder law field bondVar ensembleCutLevel)

variable [Site]

open Classical in
/-- Fields of an interval. -/
def Fd (ω : Disorder) (o n : ℕ) (fr : Bool) (k : ℕ) : ℝ :=
  if k + 1 = n ∧ fr = true then field ω (o + k) 0 else mag ω (o + k)

/-- `z` components of the bond operators of an interval. -/
def Ad (ω : Disorder) (o k : ℕ) : ℝ := ca (bondVar ω (o + k))

open Classical in
/-- `x` components of the bond operators of an interval. -/
def Bd (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ) (k : ℕ) : ℝ :=
  if (k = 0 ∧ fl = true) ∨ (k + 1 = n ∧ fr = true) ∨ frz N (bondVar ω (o + k)) then 0
  else cb (bondVar ω (o + k))

/-- The Hamiltonian of an interval with flagged ends and the sites of scale `N` frozen. -/
def isingI (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ) : Op n :=
  chain n (Fd ω o n fr) (Ad ω o) (Bd ω o n fl fr N)

open Classical in
/-- Fields of the bounded surrogate. -/
def Fs (ω : Disorder) (o n : ℕ) (fr : Bool) (k : ℕ) : ℝ :=
  if k + 1 = n ∧ fr = true then field ω (o + k) 0
  else if frz n (bondVar ω (o + k)) then field ω (o + k) 2 else mag ω (o + k)

/-- The bounded surrogate of `hamI ω o n fl fr n`. -/
def isingS (ω : Disorder) (o n : ℕ) (fl fr : Bool) : Op n :=
  chain n (Fs ω o n fr) (Ad ω o) (Bd ω o n fl fr n)

/-- Bounded interactions after retaining the words compatible with the frozen sites. -/
def extra (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ) : Op n :=
  Site.background.interval (bondVar ω) o n fl fr N

def hamI (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ) : Op n :=
  isingI ω o n fl fr N + extra ω o n fl fr N

def hamS (ω : Disorder) (o n : ℕ) (fl fr : Bool) : Op n :=
  isingS ω o n fl fr + extra ω o n fl fr n

theorem extra_empty (h : Site.background = Background.empty) (ω : Disorder) (o n : ℕ)
    (fl fr : Bool) (N : ℕ) : extra ω o n fl fr N = 0 := by
  simp [extra, h, Background.interval, Background.term, Background.empty]

theorem hamI_isHermitian (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ) :
    (hamI ω o n fl fr N).IsHermitian :=
  (chain_isHermitian _ _ _ _).add (Site.background.interval_hermitian _ _ _ _ _ _)

theorem hamS_isHermitian (ω : Disorder) (o n : ℕ) (fl fr : Bool) :
    (hamS ω o n fl fr).IsHermitian :=
  (chain_isHermitian _ _ _ _).add (Site.background.interval_hermitian _ _ _ _ _ _)

/-- All eigenvalues of the surrogate are separated by `gap n`. -/
def SepS (ω : Disorder) (o n : ℕ) (fl fr : Bool) : Prop :=
  ∀ u u' : Config n, u ≠ u' →
    gap n ≤ |(hamS_isHermitian ω o n fl fr).eigenvalues u -
      (hamS_isHermitian ω o n fl fr).eigenvalues u'|

/-- Past this width the uniform background bound is absorbed by the scale estimates. -/
def initialWidth : ℕ := ⌈Site.background.bound⌉₊

/-- An interval fails below the starting width, in the absence of a frozen interior site,
at a small surrogate gap for some choice of flags, or at a resonant neighbouring pair. -/
def fail (o n : ℕ) : Set Disorder :=
  {ω | ∀ j, o + 1 ≤ j → j < o + 1 + (n - 2) → ensembleCutLevel n < |bondVar ω j|} ∪
  {ω | ∃ fl fr : Bool, ¬ SepS ω o n fl fr} ∪
  {ω | ∃ k, k + 1 < n ∧ (bondVar ω (o + k), bondVar ω (o + k + 1)) ∈ Site.res n} ∪
  {_ω : Disorder | n < initialWidth}

theorem abs_Ad_le (ω : Disorder) (o k : ℕ) : |Ad ω o k| ≤ 1 := abs_ca_le _

theorem abs_Bd_le (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N k : ℕ) :
    |Bd ω o n fl fr N k| ≤ 1 := by
  unfold Bd
  split_ifs
  · simp
  · exact abs_cb_le _

end HeavyTail
