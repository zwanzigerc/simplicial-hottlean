/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Prelude

noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-!
# Function extensionality from univalence

A proof in Lean using HoTTLean's Type-valued Identity, Π, Σ, and J.
The statement has an explicit univalence parameter and no assumption
of function extensionality. The frontend check is a separate test.

The definitions from `isSection₀₀` to `Identity.toEquiv₀₀` reproduce HoTTLean's
`test/hott0.lean`, lines 9–51, at 31133dd5b25226ea897f8aa5e2e43b61392459eb (Apache 2.0), as
ordinary Lean definitions.
-/
namespace Derived

def isSection₀₀ {A B : Type} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

def isEquiv₀₀ {A B : Type} (f : A → B) : Type :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₀₀ f g),
        isSection₀₀ h f

def happly {A : Type} {B : A → Type} {f g : (a : A) → B a} :
    Identity f g → (a : A) → Identity (f a) (g a) :=
  fun h _ => h.rec .rfl₀

def isSection₁₀ {A : Type 1} {B : Type} (f : A → B) (g : B → A) : Type 1 :=
  ∀ (a : A), Identity (g (f a)) a

def isSection₀₁ {A : Type} {B : Type 1} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

def isEquiv₁₀ {A : Type 1} {B : Type} (f : A → B) : Type 1 :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₁₀ f g),
        isSection₀₁ h f

def transport₀ {A B : Type} (h : Identity A B) (a : A) : B :=
  h.rec a

def isEquiv₀₀_transport₀ {A B : Type} (h : Identity A B) : isEquiv₀₀ (transport₀ h) :=
  h.rec ⟨fun a => a, fun a => a, fun _ => .rfl₀, fun _ => .rfl₀⟩

def Identity.toEquiv₀₀ {A B : Type} : Identity A B → Σ (f : A → B), isEquiv₀₀ f :=
  fun h => ⟨transport₀ h, isEquiv₀₀_transport₀ h⟩

def UA : Type 1 := ∀ A B : Type, isEquiv₁₀ (@Identity.toEquiv₀₀ A B)

def Contr (X : Type) : Type :=
  Σ (x : X), ∀ y, Identity x y

def singleton (X : Type) (x : X) : Contr (Σ y, Identity x y) :=
  ⟨⟨x, .rfl₀⟩, fun z =>
    @Identity.rec X x (fun y h => Identity (⟨x, .rfl₀⟩ : Σ y, Identity x y) ⟨y, h⟩)
      .rfl₀ z.1 z.2⟩

def ap {X Y : Type} (f : X → Y) {x y : X} (p : Identity x y) :
    Identity (f x) (f y) := p.rec .rfl₀

def retract {X Y : Type} (r : X → Y) (s : Y → X)
    (h : ∀ y, Identity (r (s y)) y) (c : Contr X) : Contr Y :=
  ⟨r c.1, fun y => (ap r (c.2 (s y))).trans₀ (h y)⟩

def Post (X Y : Type) (e : Σ (p : X → Y), isEquiv₀₀ p) : Type 1 :=
  ∀ (Z : Type) (g : Z → Y), Contr (Σ (k : Z → X), Identity g (fun z => e.1 (k z)))

def postPath (X Y : Type) (p : Identity X Y) : Post X Y (Identity.toEquiv₀₀ p) :=
  @Identity.rec Type X (fun Y p => Post X Y (Identity.toEquiv₀₀ p))
    (fun Z g => singleton (Z → X) g) Y p

def post (univalence : UA) (X Y : Type) (e : Σ (p : X → Y), isEquiv₀₀ p) : Post X Y e :=
  @Identity.rec _ (Identity.toEquiv₀₀ ((univalence X Y).2.1 e)) (fun e _ => Post X Y e)
    (postPath X Y ((univalence X Y).2.1 e)) e ((univalence X Y).2.2.2 e)

def projEquiv (A : Type) (B : A → Type) (c : ∀ a, Contr (B a)) :
    isEquiv₀₀ (fun z : Σ a, B a => z.1) :=
  ⟨fun a => ⟨a, (c a).1⟩, fun a => ⟨a, (c a).1⟩,
    fun z => ap (fun y : B z.1 => (⟨z.1, y⟩ : Σ a, B a)) ((c z.1).2 z.2),
    fun _ => .rfl₀⟩

def fromGraph (A : Type) (B : A → Type)
    (s : Σ (k : A → Σ a, B a), Identity (fun a => a) (fun a => (k a).1)) :
    (a : A) → B a :=
  fun a => @Identity.rec A a (fun x _ => B x → B a)
    (fun t => t) (s.1 a).1 (happly s.2 a) (s.1 a).2

def weakFunext (univalence : UA) (A : Type) (B : A → Type) (c : ∀ a, Contr (B a)) :
    Contr ((a : A) → B a) :=
  retract (fromGraph A B) (fun f => ⟨fun a => ⟨a, f a⟩, .rfl₀⟩) (fun _ => .rfl₀)
    (post univalence (Σ a, B a) A ⟨fun z => z.1, projEquiv A B c⟩ A (fun x => x))

def Total {A : Type} {B : A → Type} (f : (a : A) → B a) : Type :=
  Σ (g : (a : A) → B a), ∀ a, Identity (f a) (g a)

def totalContr (univalence : UA) {A : Type} {B : A → Type} (f : (a : A) → B a) : Contr (Total f) :=
  retract (fun k : (a : A) → Σ b : B a, Identity (f a) b =>
      (⟨fun a => (k a).1, fun a => (k a).2⟩ : Total f))
    (fun z a => ⟨z.1 a, z.2 a⟩) (fun _ => .rfl₀)
    (weakFunext univalence A (fun a => Σ b : B a, Identity (f a) b)
        (fun a => singleton (B a) (f a)))

def cancel {X : Type} {x y : X} (p : Identity x y) :
    Identity (p.symm₀.trans₀ p) (.rfl₀ : Identity y y) :=
  @Identity.rec X x (fun y q => Identity (q.symm₀.trans₀ q) (.rfl₀ : Identity y y))
    .rfl₀ y p

def paths {X : Type} (c : Contr X) (x y : X) : Identity x y :=
  (c.2 x).symm₀.trans₀ (c.2 y)

def base {A : Type} {B : A → Type} (f : (a : A) → B a) : Total f :=
  ⟨f, fun _ => .rfl₀⟩

def ext (univalence : UA) {A : Type} {B : A → Type} {f g : (a : A) → B a}
    (h : ∀ a, Identity (f a) (g a)) : Identity f g :=
  ap (fun z : Total f => z.1) (paths (totalContr univalence f) (base f) ⟨g, h⟩)

def left (univalence : UA) {A : Type} {B : A → Type} {f g : (a : A) → B a}
    (p : Identity f g) : Identity (ext univalence (happly p)) p :=
  @Identity.rec _ f (fun _ q => Identity (ext univalence (happly q)) q)
    (ap (fun q : Identity (base f) (base f) => ap (fun z : Total f => z.1) q)
      (cancel ((totalContr univalence f).2 (base f)))) g p

def right (univalence : UA) {A : Type} {B : A → Type} {f g : (a : A) → B a}
    (h : ∀ a, Identity (f a) (g a)) : Identity (happly (ext univalence h)) h :=
  @Identity.rec (Total f) (base f)
    (fun z q => Identity (happly (ap (fun w : Total f => w.1) q)) z.2)
    .rfl₀ ⟨g, h⟩ (paths (totalContr univalence f) (base f) ⟨g, h⟩)

def funext₀₀ (univalence : UA) {A : Type} {B : A → Type} (f g : (a : A) → B a) :
    isEquiv₀₀ (@happly _ _ f g) :=
  ⟨ext univalence, ext univalence, left univalence, right univalence⟩

end Derived
#check Derived.funext₀₀
#print axioms Derived.funext₀₀
