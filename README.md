# The first twenty primes whose squares split into two different nonzero squares

## Original statement

The primes $p\le109860000049$ for which $p^2$ splits in decimal into two different nonzero squares are exactly the following twenty primes.

$$\begin{gathered}7,13,19,41,223,487,1201,1301,18493,32009,\\110237,282001,1039681,2380531,96799849,\\1012639687,4999900001,19976430247,\\20544050201,109860000049.\end{gathered}$$

## Source or original work

Pang Ern listed the twenty terms in revision eighteen. M. F. Hasler clarified the allowed order and excluded padded endings. Giovanni Resta tabulated the related sequence of Patrick De Geest.

## Definitions and assumptions

A prime $p$ qualifies if the usual decimal expansion of $p^2$ can be cut once into two different positive perfect squares. Neither block may start with zero. The larger square may occur on either side. One successful cut suffices and each prime counts once.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Pang Ern on primes whose squares split into two different nonzero squares

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A395/A395338.seq

Paper 6b2f76dbd1b735231f1fc1fd / 3 / root

SHA-256: 99d809fb679fbbe0ebdbebce646fea634c603a9b424c5e2583a7f55ffc52e23e

Pang Ern, OEIS A395338, revision forty one, lines two through five, the initial twenty entries through the last printed prime.

%S A395338 7,13,19,41,223,487,1201,1301,18493,32009,110237,282001,1039681,
%T A395338 2380531,96799849,1012639687,4999900001,19976430247,20544050201,
%U A395338 109860000049
%N A395338 Primes whose square is a concatenation of exactly 2 distinct nonzero squares.
