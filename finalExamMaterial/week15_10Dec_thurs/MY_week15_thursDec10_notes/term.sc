// #Sireum #Logika

import org.sireum._

def mult(x: Z, y: Z): Z = {
    Contract(
        Requires(y >= 0),
        Ensures(Res[Z] == x*y)
    )

    var sum: Z = 0
    var count: Z = 0

    //measure of work? (how many more iterations left?)
    //initially? we have y more iterations to do 
    //after 1 iteration? we have y - 1 iterations to do because we already did one of them 

    //in general? y - count 

    while (count < y) {
        Invariant(
            Modifies(sum, count),
            count <= y,
            sum == x*count
        )

        //measure of work: y - count

        sum = sum + x
        count = count + 1

        //measure of work: y - count

        //measure should decrease with each iteration
            //does it? yes, gets smaller each time

        //when I have no work left, then my loop should be done
            //is it? y - count == 0, y == count, loop condition would be false. 
    }

    return sum
}

/*
Use induction to prove that multRec(x, y) terminates for all
y>= 0

Base case. We must prove that multRec(x, y) terminates for the smallest
y in our domain, y = 0. We immediately return in this case, so the 
function terminates.

Inductive step. We assume the inductive hypothesis, that multRec(x, k)
terminates for some fixed k >= 0. We must prove that multRec(x, k+1)
terminates. We would go into the else since k+1 would be no smaller
than 1. The recursive call would be multRec(x, k+1-1), which is really
multRect(x,k), which terminates from our inductive hypothesis.
The function then returns, so we terminate here as well. 

*/

//wanted to find x*y by doing x + x + ... + x a total of y times
def multRec(x: Z, y: Z): Z = {
    Contract(
        Requires(y >= 0),
        Ensures(Res[Z] == x*y)
    )

    var answer: Z = 0

    //y == 0 was our base case
    if (y == 0) {
        answer = 0
    } else {
        //is our recursive case
        var temp: Z = mult(x, y-1)
        answer = x + temp
    }

    return answer
}

def collatz(n: Z): Z = {
    Contract(
        Requires(n > 0),
        Ensures(Res[Z] == 1)
    )

    //what if n is 52?
    //cur = ? 52->26->13->40->20->10->5->16->8->4->2->1

    var cur: Z = n
    while (cur > 1) {
        Invariant(
            Modifies(cur),
            cur >= 1        //what else could we say?
        )

        if (cur % 2 == 0) {
            cur = cur / 2
        } else {
            cur = 3 * cur + 1
        }
    }

    return cur
}