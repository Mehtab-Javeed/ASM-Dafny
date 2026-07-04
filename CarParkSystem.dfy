
module CarParkSystem {

  // CarPark models the secure car park system.
  // It uses a simplified representation of parking spaces, subscriptions, and reserved area management.
  class CarPark {
    // Total number of parking spaces in the car park.
    var capacity: nat                    
    // Number of spaces reserved for subscriptions.
    var reservedSpaces: nat              
    // Total number of currently occupied spaces.
    var occupiedSpaces: nat              
    // A set of car registration numbers that have a valid subscription.
    var subscriptionRegistrations: set<int> 
    // Indicates if reserved area restrictions are lifted (e.g., during weekends).
    var reservedAreaOpen: bool           

    // Invariant: The number of occupied spaces must be between 0 and the total capacity,
    // and the number of subscription registrations must not exceed the reserved spaces.
    predicate valid() 
      reads this
    {
      0 <= occupiedSpaces <= capacity &&
      |subscriptionRegistrations| <= reservedSpaces
    }

    // Constructor: Initialize a new car park with a given capacity and reserved spaces.
    // Preconditions: 
    //   - cap > 0 ensures that there is at least one space.
    //   - reserved <= cap ensures you are not reserving more spaces than available.
    // Postconditions: 
    //   - capacity, reservedSpaces, occupiedSpaces, subscriptionRegistrations, and reservedAreaOpen
    //     are set to the specified initial values.
    //   - valid() invariant holds.
    constructor(cap: nat, reserved: nat)
      requires cap > 0 && reserved <= cap
      ensures capacity == cap
      ensures reservedSpaces == reserved
      ensures occupiedSpaces == 0
      ensures subscriptionRegistrations == {}
      ensures reservedAreaOpen == false
      ensures valid()
    {
      capacity := cap;
      reservedSpaces := reserved;
      occupiedSpaces := 0;
      subscriptionRegistrations := {};
      reservedAreaOpen := false;
    }

    // Non-reserved entry/exit and availability methods

    // enterCarPark: Allows a non-reserved car to enter the car park.
    // On weekdays, non-reserved entry is permitted only if more than 5 spaces remain in the non-reserved portion.
    // On weekends, any available space may be used.
    //
    // Preconditions:
    //   - The car park must be in a valid state.
    // Postconditions:
    //   - If success is true, occupiedSpaces increases by one.
    //   - The valid() invariant is maintained.
    method enterCarPark(isWeekend: bool) returns (success: bool)
      requires valid()
      modifies this
      ensures valid()
      ensures success ==> occupiedSpaces == old(occupiedSpaces) + 1
    {
      if isWeekend {
        if (occupiedSpaces < capacity) {
          // On weekends, use any available space.
          occupiedSpaces := occupiedSpaces + 1;
          success := true;
        } else {
          success := false;
        }
      } else {
        // On weekdays, only allow entry if more than 5 non-reserved spaces remain.
        if ((capacity - reservedSpaces) - occupiedSpaces > 5) {
          occupiedSpaces := occupiedSpaces + 1;
          success := true;
        } else {
          success := false;
        }
      }
    }

    // leaveCarPark: Allows any car to leave the car park.
    //
    // Preconditions:
    //   - The car park must be in a valid state and at least one car must be present (occupiedSpaces > 0).
    // Postconditions:
    //   - If success is true, occupiedSpaces decreases by one.
    //   - The valid() invariant is maintained.
    method leaveCarPark() returns (success: bool)
      requires valid() && occupiedSpaces > 0
      modifies this
      ensures valid()
      ensures success ==> occupiedSpaces == old(occupiedSpaces) - 1
    {
      occupiedSpaces := occupiedSpaces - 1;
      success := true;
    }

    // checkAvailability: Reports the number of non-reserved free spaces.
    // On weekdays, only non-reserved spaces are available;
    // on weekends, all remaining spaces are available.
    //
    // Preconditions:
    //   - The car park must be in a valid state.
    // Postconditions:
    //   - The returned available spaces will never exceed capacity minus occupiedSpaces.
    method checkAvailability(isWeekend: bool) returns (available: nat)
      requires valid()
      ensures available <= capacity - occupiedSpaces
    {
      if isWeekend {
        available := capacity - occupiedSpaces;
      } else {
        if (capacity >= reservedSpaces + occupiedSpaces) {
          available := (capacity - reservedSpaces) - occupiedSpaces;
        } else {
          available := 0;
        }
      }
    }

    // Reserved area methods

    // enterReservedCarPark: Allows a car with a valid subscription to enter the reserved area on a weekday,
    // or any car on a weekend when reserved restrictions are lifted.
    // The method accepts a car registration number (reg) as input.
    //
    // Preconditions:
    //   - The car park must be in a valid state.
    // Postconditions:
    //   - If there is available space and the car is permitted (by weekend status or subscription), occupiedSpaces increases.
    //   - The valid() invariant is maintained.
    method enterReservedCarPark(reg: int, isWeekend: bool) returns (success: bool)
      requires valid()
      modifies this
      ensures valid()
    {
      // If it's a weekend or the car's registration number is in the subscription list, allow entry.
      if (isWeekend || reg in subscriptionRegistrations) {
        if (occupiedSpaces < capacity) {
          occupiedSpaces := occupiedSpaces + 1;
          success := true;
        } else {
          success := false;
        }
      } else {
        success := false;
      }
    }

    // makeSubscription: Registers a car for a reserved space subscription.
    // The car registration number (reg) is used as a unique identifier.
    //
    // Preconditions:
    //   - The car park must be in a valid state.
    // Postconditions:
    //   - If the registration is successful, the car number is added to subscriptionRegistrations.
    //   - The valid() invariant is maintained.
    method makeSubscription(reg: int) returns (success: bool)
      requires valid()
      modifies this
      ensures valid()
    {
      if (|subscriptionRegistrations| < reservedSpaces && reg !in subscriptionRegistrations) {
         // Add the car registration number to the subscription set.
         subscriptionRegistrations := subscriptionRegistrations + {reg};
         success := true;
      } else {
         success := false;
      }
    }

    // openReservedArea: Opens the reserved area, lifting parking restrictions (e.g., on weekends).
    //
    // Postconditions:
    //   - reservedAreaOpen is set to true.
    method openReservedArea()
      modifies this
      ensures reservedAreaOpen
    {
      reservedAreaOpen := true;
    }

    // closeCarPark: Closes the car park by "towing" all remaining cars.
    // Returns the number of cars that were towed.
    //
    // Preconditions:
    //   - The car park must be in a valid state.
    // Postconditions:
    //   - occupiedSpaces becomes 0 (i.e., the car park is empty).
    method closeCarPark() returns (towed: nat)
      requires valid()
      modifies this
      ensures occupiedSpaces == 0
    {
      towed := occupiedSpaces;
      occupiedSpaces := 0;
    }
  }

  // Main program demonstrating the CarPark functionality.
  method Main() {
    // Initialize a car park: capacity 100, with 20 reserved spaces.
    var cp := new CarPark(100, 20);

    // Test non-reserved entry on a weekday.
    print "Weekday non-reserved availability: ";
    var avail := cp.checkAvailability(false);
    print avail;
    print "\n";
    var success := cp.enterCarPark(false);
    if (success) {
      print "Non-reserved car entered successfully on weekday.\n";
    } else {
      print "Non-reserved car could not enter on weekday.\n";
    }

    // Test subscription registration.
    // Here the car registration number 1234 is provided as input.
    print "Registering subscription for car with reg 1234...\n";
    var subSuccess := cp.makeSubscription(1234);
    if (subSuccess) {
      print "Subscription for reg 1234 created successfully.\n";
    } else {
      print "Subscription for reg 1234 failed.\n";
    }

    // Test reserved entry on a weekday for a subscribed car.
    // The car registration number (1234) is used to verify access.
    print "Attempting reserved entry on weekday for reg 1234...\n";
    var reservedSuccess := cp.enterReservedCarPark(1234, false);
    if (reservedSuccess) {
      print "Reserved entry (weekday) successful for reg 1234.\n";
    } else {
      print "Reserved entry (weekday) failed for reg 1234.\n";
    }

    // Test reserved entry on a weekday for a non-subscribed car.
    print "Attempting reserved entry on weekday for reg 5678 (no subscription)...\n";
    reservedSuccess := cp.enterReservedCarPark(5678, false);
    if (reservedSuccess) {
      print "Reserved entry (weekday) successful for reg 5678.\n";
    } else {
      print "Reserved entry (weekday) failed for reg 5678.\n";
    }

    // Test non-reserved availability on weekend.
    print "Weekend non-reserved availability: ";
    avail := cp.checkAvailability(true);
    print avail;
    print "\n";

    // Test reserved entry on weekend for a non-subscribed car.
    // Even though car 5678 doesn't have a subscription, entry is allowed on the weekend.
    print "Attempting reserved entry on weekend for reg 5678...\n";
    reservedSuccess := cp.enterReservedCarPark(5678, true);
    if (reservedSuccess) {
      print "Reserved entry (weekend) successful for reg 5678.\n";
    } else {
      print "Reserved entry (weekend) failed for reg 5678.\n";
    }

    // Test a car leaving the car park.
    if cp.occupiedSpaces > 0 {
      success := cp.leaveCarPark();
      if (success) {
        print "Car left the car park successfully.\n";
      } else {
        print "Car failed to leave the car park.\n";
      }
    } else {
      print "No cars available to leave.\n";
    }

    // Test closing the car park.
    print "Closing car park...\n";
    var towed := cp.closeCarPark();
    print "Car park closed. Towed ";
    print towed;
    print " cars.\n";
  }
}

