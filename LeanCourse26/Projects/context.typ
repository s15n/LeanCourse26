
*Definition:*

Let $X$ be a topological space and $k>= 1$.

We define the set $exp_k X := {Lambda subset X mid(|) 1 <= hash Lambda <= k}$./*#footnote[
    Zur Notation: Wir werden hier dieselbe wie in @paper benutzen; diese ist folgendermaßen motiviert:
    Mit etwas Interpretationsspeielraum kann man $exp_k X$ als die $k$-te Teilsumme folgender Reihe verstehen:
    $
    exp X = emptyset + X + X^2/2! + X^3/3! + dots.c
    $
    Für einen Hierbei nicht-endlichen topologischen Raum hat das folgenden Sinn: $X^n/n!$ soll bedeuten, dass wir alle $n$#sym.hyph.nobreak;Tupel aus $X$ bilden, in denen alle Elemente unterschiedlich sind (denn das sind mengentheoretisch fast alle), und durch die $n!$ Permutationen teilen, für ungeordnete Tupel. So gesehen beschreibt $X^n/n!$ den ungeordneten Konfigurationsraum.
  ]*/

  //Für $k>= 1$ ist $ex(k) := {Lambda subset SS^1 mid(|) \#Lambda <= k}$.

  /*Notiere die Elemente von $X_k$ als
  $
  {e^(2 pi ii t_1), ..., e^(2 pi ii t_k)} =: [t_1,...,t_k] "für" 0 <= t_1 <= ... <= t_k <= 1
  $
  Bemerke, dass es für jedes Element von $X_k$ eine solche Wahl von $t_1,...,t_k$ gibt.*/

  /*$ex(k)$ bekommt nach Definition die Topologie, die die Abbildung
  $
  ex(k) &--> (SS^1)^k\/eqrel \
  {λ_1,...,λ_k} &mapsto.long [λ_1,...,λ_k]
  $
  zu einem Homöomorphismus macht. Hierbei ist
  $
  (λ_1,...,λ_k) eqop (μ_1,...,μ_k) :<==> {λ_1,...,λ_k} = {μ_1,...,μ_k}
  $
  womit die Abbildung wohldefiniert ist.*/
  #let finmap = $Q$
  #let eqrel = $class("normal", tilde)$

Consider the surjective map
    $
    finmap : X^k -->& exp_k X \
    (x_1,...,x_k) mapsto.long& {x_1,...,x_k}.
    $

Impose on $exp_k X$ the topologie, such that #finmap is a quotient map:
    $
    U subset exp_k X "open" :<==> finmap^(-1)(U) subset X^k "open."
    $
This is called the "final topology" or "coinduced" in Lean.

It can be written as $X^k \/ eqrel_finmap ≅ exp_k X$ (with $eqrel_finmap$ interpreted correctly).

The space $exp_k X$ is called the $k$-th *finite subset space* of $X$.



//#pagebreak(weak: true)

/*== Beispiel 4m/- // : Ein "besseres" Klavier

#[Abschnitt: 3:37]

//// page
#[3:37]

- Sei $F$ Raum der Frequenzen modulo Oktaven.

- Zwei Töne unterscheiden sich um eine Oktave, wenn sich ihre Frequenzen um den Faktor $2$ unterscheiden. Zwei benachbarte Halbtöne unterscheiden sich um den Faktor $root(12,2)$.

- Also ist $F ≅ II \/_(0 ~ 1) ≅ SS^1$ via $[2^n dot f] mapsto [log_2 f] mapsto e^(2 pi ii dot log_2 f)$ für $n in ZZ$ und $1 <= f <= 2$.

  : Markierungen auf dem Zahlenstrahl/Kreis?

- Wir betrachten den Raum $exp_1 (F)$. Wie für jede Menge $X$ ist diese $≅ F$. : Kreis

- Wir betrachten nun $exp_2 (F)$ bzw. $exp_2 (SS^1)$ : Möbiusband

---*/

// behalten?

*Properties:*

/*- Eine Abbildung der Form
  $
  f: y mapsto.long& {f_1 (y), ..., f_k (y)}
  $
  mit stetigen $f_1,...,f_k$
  ist eine stetige Abbildung nach $exp_k X$.*/

/*Eine stetige Abbildung nach $exp_k X$ kann also durch eine stetige Abbildung nach $X^k$ definiert werden. Mit anderen Worten:
Sind $f_1,...,f_k:Y->X$ stetig, so induzieren diese eine stetige Abbildung
$
f : Y -->& exp_k X \
y mapsto.long& {f_1 (y), ..., f_k (y)}
$

Denn diese ist $finmap compose (f_1,...,f_k)$.*/

- $exp_k$ can also be applied to continuous maps $f: X -> Y$ to get an induced map
  $
  exp_k f : exp_k X -->& exp_k Y \
  Λ mapsto.long& f(Λ).
  $
  On the right, we have the image of $f$.
  This is continuous and
  with that, $exp_k$ defines an endofunctor within the category of topological spaces.

- There is a canonical continuous map $X->exp_k X$ defined as $x mapsto {x}$.

- If $X$ is compact, $exp_k X$ is compact as well.

- If $f,g: X -> Y$ are homotopic, the induced maps $exp_k f$ and $exp_k g$ are homotopic as well.

  The induced homotopy of $H:II times X -> Y$ is
  $
    II times exp_k X -->& exp_k Y \
    (t, Lambda) mapsto.long& H(t,-)(Lambda).
  $
  On the right we have the image of a partially applied $H$. It is the same as $H({t} times Lambda)$ or ${H(t,lambda) mid(|) lambda in Lambda}$.

- If $X$ is a Hausdorff ("T2") space, $exp_k X$ is a Hausdorff space as well.
